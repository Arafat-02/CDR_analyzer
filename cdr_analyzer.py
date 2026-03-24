"""
CDR Pattern Analyzer v3.1 - with Optimized Link Analysis
Handles large graphs efficiently with sampling and filtering
"""

import tkinter as tk
from tkinter import filedialog, messagebox, ttk
import pandas as pd
import folium
import matplotlib.pyplot as plt
from collections import Counter, defaultdict
import io
import os
import threading
import socket
import webbrowser
from datetime import datetime
import warnings
import random
warnings.filterwarnings('ignore')

try:
    from PIL import Image, ImageTk
except ImportError:
    Image = None
    ImageTk = None

from selenium import webdriver
from selenium.webdriver.chrome.service import Service
from selenium.webdriver.chrome.options import Options
from selenium.common.exceptions import WebDriverException

try:
    from webdriver_manager.chrome import ChromeDriverManager
except ImportError:
    ChromeDriverManager = None


class SimpleGraph:
    """Simple graph implementation optimized for large datasets"""
    
    def __init__(self):
        self.adjacency = defaultdict(dict)
        self.nodes = set()
        self.edges = []
    
    def add_edge(self, u, v, weight=1):
        """Add an edge between nodes u and v with given weight"""
        u_str = str(u)
        v_str = str(v)
        self.nodes.add(u_str)
        self.nodes.add(v_str)
        self.adjacency[u_str][v_str] = weight
        self.adjacency[v_str][u_str] = weight
        self.edges.append((u_str, v_str, weight))
    
    def number_of_nodes(self):
        return len(self.nodes)
    
    def number_of_edges(self):
        return len(self.edges)
    
    def degree(self, node):
        """Get degree of a node"""
        return len(self.adjacency.get(str(node), {}))
    
    def degrees(self):
        """Get degrees of all nodes"""
        return {node: self.degree(node) for node in self.nodes}
    
    def get_edge_weight(self, u, v):
        """Get weight of edge between u and v"""
        u_str = str(u)
        v_str = str(v)
        return self.adjacency.get(u_str, {}).get(v_str, 0)
    
    def get_edges_with_weights(self):
        """Return all edges with weights"""
        return self.edges
    
    def get_neighbors(self, node):
        """Get neighbors of a node"""
        return list(self.adjacency.get(str(node), {}).keys())
    
    def connected_components(self):
        """Find connected components using BFS"""
        visited = set()
        components = []
        
        for node in self.nodes:
            if node not in visited:
                component = []
                queue = [node]
                visited.add(node)
                
                while queue:
                    current = queue.pop(0)
                    component.append(current)
                    for neighbor in self.get_neighbors(current):
                        if neighbor not in visited:
                            visited.add(neighbor)
                            queue.append(neighbor)
                
                components.append(component)
        
        return components
    
    def degree_centrality(self):
        """Calculate degree centrality"""
        if not self.nodes:
            return {}
        
        max_degree = max([self.degree(n) for n in self.nodes]) if self.nodes else 1
        if max_degree == 0:
            return {n: 0 for n in self.nodes}
        
        return {node: self.degree(node) / max_degree for node in self.nodes}
    
    def pagerank(self, damping=0.85, max_iter=100, tol=1e-6):
        """Simple PageRank implementation"""
        if not self.nodes:
            return {}
        
        n = len(self.nodes)
        node_list = list(self.nodes)
        
        # Initialize ranks
        ranks = {node: 1.0 / n for node in self.nodes}
        
        for _ in range(max_iter):
            new_ranks = {}
            for node in self.nodes:
                incoming_sum = 0
                for other in self.nodes:
                    if node in self.get_neighbors(other):
                        weight = self.get_edge_weight(other, node)
                        out_degree = self.degree(other)
                        if out_degree > 0:
                            incoming_sum += ranks[other] * (weight / out_degree)
                
                new_ranks[node] = (1 - damping) / n + damping * incoming_sum
            
            diff = sum(abs(new_ranks[node] - ranks[node]) for node in self.nodes)
            ranks = new_ranks
            if diff < tol:
                break
        
        return ranks
    
    def get_top_nodes(self, limit=50):
        """Get top nodes by degree for visualization"""
        degrees = self.degrees()
        top_nodes = sorted(degrees.items(), key=lambda x: x[1], reverse=True)[:limit]
        return set([node for node, _ in top_nodes])
    
    def get_subgraph(self, nodes):
        """Extract subgraph containing only specified nodes"""
        subgraph = SimpleGraph()
        for u, v, w in self.edges:
            if u in nodes and v in nodes:
                subgraph.add_edge(u, v, w)
        return subgraph


class CDRAnalyzerApp:
    """Main application class for CDR Pattern Analyzer with Optimized Link Analysis"""
    
    def __init__(self, root):
        self.root = root
        self.root.title("CDR Pattern Analyzer v3.1 - Optimized Link Analysis")
        self.root.geometry("1400x900")
        self.root.configure(bg="#2E3440")
        
        # Data storage
        self.df = None
        self.freq_df = None
        self.map_file = None
        self.live_feed_running = False
        self.live_socket = None
        self.live_thread = None
        self.link_graph = None
        self.link_centrality = None
        
        # Configure styles
        self._setup_styles()
        
        # Create UI components
        self._create_menu()
        self._create_toolbar()
        self._create_filter_frame()
        self._create_notebook()
        self._create_status_bar()
        
        # Configure grid weights
        self.root.grid_rowconfigure(3, weight=1)
        self.root.grid_columnconfigure(0, weight=1)
        
        self.log("Application initialized. Ready to load data.")
    
    def _setup_styles(self):
        """Configure ttk styles for modern look"""
        style = ttk.Style()
        style.theme_use("clam")
        
        bg_color = "#2E3440"
        fg_color = "#ECEFF4"
        button_bg = "#4C566A"
        button_active = "#81A1C1"
        
        style.configure("TFrame", background=bg_color)
        style.configure("TLabel", background=bg_color, foreground=fg_color, font=("Segoe UI", 10))
        style.configure("TButton", background=button_bg, foreground=fg_color, 
                       font=("Segoe UI", 9, "bold"), padding=6)
        style.map("TButton", background=[("active", button_active)])
        
        style.configure("TLabelframe", background=bg_color, foreground=fg_color,
                       font=("Segoe UI", 10, "bold"))
        style.configure("TLabelframe.Label", background=bg_color, foreground=fg_color)
        
        style.configure("Treeview", background="#3B4252", foreground=fg_color,
                       fieldbackground="#3B4252", font=("Segoe UI", 9))
        style.configure("Treeview.Heading", background="#4C566A", foreground=fg_color,
                       font=("Segoe UI", 9, "bold"))
        
        style.configure("TEntry", fieldbackground="#434C5E", foreground=fg_color,
                       font=("Segoe UI", 10))
        
        style.configure("TText", background="#434C5E", foreground=fg_color)
    
    def _create_menu(self):
        """Create application menu bar"""
        menubar = tk.Menu(self.root)
        self.root.config(menu=menubar)
        
        file_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="File", menu=file_menu)
        file_menu.add_command(label="Load CDR File", command=self.load_file, accelerator="Ctrl+O")
        file_menu.add_separator()
        file_menu.add_command(label="Export Results", command=self.export_results)
        file_menu.add_command(label="Export Map as PNG", command=self.export_map_png)
        file_menu.add_separator()
        file_menu.add_command(label="Exit", command=self.root.quit)
        
        analysis_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="Analysis", menu=analysis_menu)
        analysis_menu.add_command(label="Frequency Analysis", command=self.show_frequency)
        analysis_menu.add_command(label="Link Analysis", command=self.show_link_analysis)
        analysis_menu.add_command(label="Advanced Analysis", command=self.advanced_analysis)
        analysis_menu.add_command(label="BTS Clustering", command=self.bts_clustering)
        analysis_menu.add_command(label="Anomaly Detection", command=self.anomaly_detection)
        
        view_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="View", menu=view_menu)
        view_menu.add_command(label="Generate Map", command=self.generate_map)
        view_menu.add_command(label="Export Link Graph", command=self.export_link_graph)
        view_menu.add_command(label="Clear Log", command=self.clear_log)
        
        help_menu = tk.Menu(menubar, tearoff=0)
        menubar.add_cascade(label="Help", menu=help_menu)
        help_menu.add_command(label="About", command=self.show_about)
    
    def _create_toolbar(self):
        """Create toolbar with action buttons"""
        toolbar = ttk.Frame(self.root)
        toolbar.grid(row=0, column=0, padx=10, pady=5, sticky="ew")
        
        buttons = [
            ("📂 Load File", self.load_file),
            ("📊 Frequency", self.show_frequency),
            ("🔗 Link Analysis", self.show_link_analysis),
            ("🗺️ Generate Map", self.generate_map),
            ("🔬 Advanced", self.advanced_analysis),
            ("🔍 Keyword Search", self.keyword_search),
            ("💾 Export", self.export_results),
            ("📸 Export Map PNG", self.export_map_png),
            ("📡 Start Live Feed", self.start_live_feed),
            ("🛑 Stop Live Feed", self.stop_live_feed),
        ]
        
        for i, (text, command) in enumerate(buttons):
            btn = ttk.Button(toolbar, text=text, command=command)
            btn.grid(row=0, column=i, padx=2)
    
    def _create_filter_frame(self):
        """Create filter controls frame"""
        filter_frame = ttk.LabelFrame(self.root, text="Data Filters", padding=10)
        filter_frame.grid(row=1, column=0, padx=10, pady=5, sticky="ew")
        
        # Row 0
        ttk.Label(filter_frame, text="Start DateTime:").grid(row=0, column=0, padx=5, pady=2, sticky="e")
        self.start_entry = ttk.Entry(filter_frame, width=25)
        self.start_entry.grid(row=0, column=1, padx=5, pady=2)
        self.start_entry.insert(0, "YYYY-MM-DD HH:MM:SS")
        self.start_entry.bind("<FocusIn>", lambda e: self.start_entry.delete(0, tk.END) if self.start_entry.get() == "YYYY-MM-DD HH:MM:SS" else None)
        
        ttk.Label(filter_frame, text="End DateTime:").grid(row=0, column=2, padx=5, pady=2, sticky="e")
        self.end_entry = ttk.Entry(filter_frame, width=25)
        self.end_entry.grid(row=0, column=3, padx=5, pady=2)
        self.end_entry.insert(0, "YYYY-MM-DD HH:MM:SS")
        self.end_entry.bind("<FocusIn>", lambda e: self.end_entry.delete(0, tk.END) if self.end_entry.get() == "YYYY-MM-DD HH:MM:SS" else None)
        
        # Row 1
        ttk.Label(filter_frame, text="Keyword/IMEI/Number:").grid(row=1, column=0, padx=5, pady=2, sticky="e")
        self.search_entry = ttk.Entry(filter_frame, width=25)
        self.search_entry.grid(row=1, column=1, padx=5, pady=2)
        
        # Min calls threshold for link analysis
        ttk.Label(filter_frame, text="Min Calls for Links:").grid(row=1, column=2, padx=5, pady=2, sticky="e")
        self.min_calls_var = tk.StringVar(value="1")
        self.min_calls_entry = ttk.Entry(filter_frame, width=10, textvariable=self.min_calls_var)
        self.min_calls_entry.grid(row=1, column=3, padx=5, pady=2)
        
        # Max nodes to display
        ttk.Label(filter_frame, text="Max Nodes to Display:").grid(row=1, column=4, padx=5, pady=2, sticky="e")
        self.max_nodes_var = tk.StringVar(value="50")
        self.max_nodes_entry = ttk.Entry(filter_frame, width=10, textvariable=self.max_nodes_var)
        self.max_nodes_entry.grid(row=1, column=5, padx=5, pady=2)
        
        ttk.Button(filter_frame, text="Apply Filters", command=self.apply_filters).grid(row=1, column=6, padx=5, pady=2)
        ttk.Button(filter_frame, text="Clear Filters", command=self.clear_filters).grid(row=1, column=7, padx=5, pady=2)
    
    def _create_notebook(self):
        """Create notebook with tabs for different views"""
        self.notebook = ttk.Notebook(self.root)
        self.notebook.grid(row=2, column=0, padx=10, pady=5, sticky="nsew")
        
        # Tab 1: Data Preview
        self.preview_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.preview_frame, text="📋 Data Preview")
        self._create_preview_tab()
        
        # Tab 2: Frequency Analysis
        self.freq_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.freq_frame, text="📊 Frequency Analysis")
        self._create_frequency_tab()
        
        # Tab 3: Link Analysis
        self.link_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.link_frame, text="🔗 Link Analysis")
        self._create_link_analysis_tab()
        
        # Tab 4: Analysis Log
        self.log_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.log_frame, text="📝 Analysis Log")
        self._create_log_tab()
        
        # Tab 5: Statistics
        self.stats_frame = ttk.Frame(self.notebook)
        self.notebook.add(self.stats_frame, text="📈 Statistics")
        self._create_stats_tab()
    
    def _create_preview_tab(self):
        """Create data preview table"""
        tree_container = ttk.Frame(self.preview_frame)
        tree_container.pack(expand=True, fill="both", padx=5, pady=5)
        
        self.preview_tree = ttk.Treeview(tree_container, show="headings", height=20)
        v_scrollbar = ttk.Scrollbar(tree_container, orient="vertical", command=self.preview_tree.yview)
        h_scrollbar = ttk.Scrollbar(tree_container, orient="horizontal", command=self.preview_tree.xview)
        self.preview_tree.configure(yscrollcommand=v_scrollbar.set, xscrollcommand=h_scrollbar.set)
        
        self.preview_tree.grid(row=0, column=0, sticky="nsew")
        v_scrollbar.grid(row=0, column=1, sticky="ns")
        h_scrollbar.grid(row=1, column=0, sticky="ew")
        
        tree_container.grid_rowconfigure(0, weight=1)
        tree_container.grid_columnconfigure(0, weight=1)
        
        self.preview_tree.bind("<Double-1>", self.analyze_record)
    
    def _create_frequency_tab(self):
        """Create frequency analysis table"""
        tree_container = ttk.Frame(self.freq_frame)
        tree_container.pack(expand=True, fill="both", padx=5, pady=5)
        
        self.tree = ttk.Treeview(tree_container, columns=("Pair", "Frequency"), show="headings", height=20)
        self.tree.heading("Pair", text="Caller → Receiver Pair")
        self.tree.heading("Frequency", text="Call Count")
        self.tree.column("Pair", width=400)
        self.tree.column("Frequency", width=100, anchor="center")
        
        v_scrollbar = ttk.Scrollbar(tree_container, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=v_scrollbar.set)
        
        self.tree.pack(side="left", expand=True, fill="both")
        v_scrollbar.pack(side="right", fill="y")
    
    def _create_link_analysis_tab(self):
        """Create link analysis tab with network visualization controls"""
        # Control frame
        control_frame = ttk.Frame(self.link_frame)
        control_frame.pack(fill="x", padx=5, pady=5)
        
        ttk.Label(control_frame, text="Link Analysis Options:").pack(side="left", padx=5)
        
        # Centrality metric selector
        ttk.Label(control_frame, text="Centrality Metric:").pack(side="left", padx=5)
        self.centrality_var = tk.StringVar(value="degree")
        centrality_combo = ttk.Combobox(control_frame, textvariable=self.centrality_var, 
                                        values=["degree", "pagerank"],
                                        width=15, state="readonly")
        centrality_combo.pack(side="left", padx=5)
        
        # Show labels option
        self.show_labels_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(control_frame, text="Show Labels", 
                       variable=self.show_labels_var).pack(side="left", padx=10)
        
        # Sample mode for large graphs
        self.sample_mode_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(control_frame, text="Sample Mode (Top 50 nodes)", 
                       variable=self.sample_mode_var).pack(side="left", padx=10)
        
        # Buttons
        ttk.Button(control_frame, text="Generate Link Graph", 
                  command=self.generate_link_graph).pack(side="left", padx=5)
        ttk.Button(control_frame, text="Export Graph", 
                  command=self.export_link_graph).pack(side="left", padx=5)
        
        # Graph display area (text for stats)
        self.link_stats_text = tk.Text(self.link_frame, wrap="word", bg="#2E3440", fg="#ECEFF4",
                                        font=("Consolas", 10), height=15)
        self.link_stats_text.pack(expand=True, fill="both", padx=5, pady=5)
        
        scrollbar = ttk.Scrollbar(self.link_frame, orient="vertical", command=self.link_stats_text.yview)
        self.link_stats_text.configure(yscrollcommand=scrollbar.set)
        scrollbar.pack(side="right", fill="y")
    
    def _create_log_tab(self):
        """Create analysis log text area"""
        self.log_text = tk.Text(self.log_frame, wrap="word", bg="#2E3440", fg="#ECEFF4",
                                 font=("Consolas", 10), height=20)
        scrollbar = ttk.Scrollbar(self.log_frame, orient="vertical", command=self.log_text.yview)
        self.log_text.configure(yscrollcommand=scrollbar.set)
        
        self.log_text.pack(side="left", expand=True, fill="both", padx=5, pady=5)
        scrollbar.pack(side="right", fill="y")
    
    def _create_stats_tab(self):
        """Create statistics display"""
        self.stats_text = tk.Text(self.stats_frame, wrap="word", bg="#2E3440", fg="#ECEFF4",
                                   font=("Consolas", 11), height=20)
        scrollbar = ttk.Scrollbar(self.stats_frame, orient="vertical", command=self.stats_text.yview)
        self.stats_text.configure(yscrollcommand=scrollbar.set)
        
        self.stats_text.pack(side="left", expand=True, fill="both", padx=5, pady=5)
        scrollbar.pack(side="right", fill="y")
    
    def _create_status_bar(self):
        """Create status bar"""
        self.status_var = tk.StringVar()
        self.status_var.set("Ready")
        status_bar = tk.Label(self.root, textvariable=self.status_var, bd=1, relief="sunken",
                               anchor="w", bg="#3B4252", fg="#ECEFF4", font=("Segoe UI", 9))
        status_bar.grid(row=3, column=0, sticky="ew", padx=10, pady=5)
    
    def log(self, msg):
        """Add message to log and update status"""
        timestamp = datetime.now().strftime("%H:%M:%S")
        log_msg = f"[{timestamp}] {msg}"
        self.log_text.insert(tk.END, log_msg + "\n")
        self.log_text.see(tk.END)
        self.status_var.set(msg)
        self.root.update_idletasks()
    
    def clear_log(self):
        """Clear the log text area"""
        self.log_text.delete(1.0, tk.END)
        self.log("Log cleared.")
    
    def update_stats(self):
        """Update statistics tab with current data summary"""
        self.stats_text.delete(1.0, tk.END)
        
        if self.df is None or self.df.empty:
            self.stats_text.insert(tk.END, "No data loaded. Please load a CDR file.\n")
            return
        
        try:
            self.stats_text.insert(tk.END, "=" * 50 + "\n")
            self.stats_text.insert(tk.END, "CDR DATA STATISTICS\n")
            self.stats_text.insert(tk.END, "=" * 50 + "\n\n")
            
            self.stats_text.insert(tk.END, f"Total Records: {len(self.df):,}\n")
            self.stats_text.insert(tk.END, f"Columns: {len(self.df.columns)}\n")
            
            if 'Capture_Time' in self.df.columns and not self.df['Capture_Time'].isna().all():
                self.stats_text.insert(tk.END, f"Date Range: {self.df['Capture_Time'].min()} to {self.df['Capture_Time'].max()}\n\n")
            
            if 'Caller' in self.df.columns:
                self.stats_text.insert(tk.END, f"Unique Callers: {self.df['Caller'].nunique():,}\n")
            if 'Receiver' in self.df.columns:
                self.stats_text.insert(tk.END, f"Unique Receivers: {self.df['Receiver'].nunique():,}\n")
            
            if self.link_graph is not None and self.link_graph.number_of_nodes() > 0:
                self.stats_text.insert(tk.END, "\n" + "=" * 50 + "\n")
                self.stats_text.insert(tk.END, "NETWORK METRICS\n")
                self.stats_text.insert(tk.END, "=" * 50 + "\n")
                self.stats_text.insert(tk.END, f"Nodes (Unique Numbers): {self.link_graph.number_of_nodes():,}\n")
                self.stats_text.insert(tk.END, f"Edges (Connections): {self.link_graph.number_of_edges():,}\n")
                
                if self.link_graph.number_of_nodes() > 0:
                    components = self.link_graph.connected_components()
                    self.stats_text.insert(tk.END, f"Connected Components: {len(components)}\n")
            
        except Exception as e:
            self.stats_text.insert(tk.END, f"Error generating statistics: {e}\n")
    
    def load_file(self):
        """Load CDR file (CSV or Excel)"""
        file_path = filedialog.askopenfilename(
            title="Select CDR File",
            filetypes=[
                ("Data files", "*.csv *.xlsx *.xls"),
                ("CSV files", "*.csv"),
                ("Excel files", "*.xlsx *.xls"),
                ("All files", "*.*")
            ]
        )
        if not file_path:
            return
        
        try:
            self.log(f"Loading file: {os.path.basename(file_path)}")
            
            if file_path.endswith(".csv"):
                self.df = pd.read_csv(file_path, encoding='utf-8', low_memory=False)
            else:
                self.df = pd.read_excel(file_path)
            
            self.df.columns = [c.strip().replace(" ", "_").replace("-", "_") for c in self.df.columns]
            
            if "Capture_Time" in self.df.columns:
                self.df["Capture_Time"] = pd.to_datetime(self.df["Capture_Time"], errors="coerce")
            
            self._update_preview()
            self.update_stats()
            self.show_frequency()
            
            self.log(f"File loaded successfully. {len(self.df)} records, {len(self.df.columns)} columns.")
            
        except Exception as e:
            self.log(f"Error loading file: {e}")
            messagebox.showerror("Error", f"Failed to load file:\n{str(e)}")
    
    def _update_preview(self):
        """Update data preview table"""
        if self.df is None or self.df.empty:
            return
        
        self.preview_tree.delete(*self.preview_tree.get_children())
        
        columns = list(self.df.columns)
        self.preview_tree["columns"] = columns
        for col in columns:
            self.preview_tree.heading(col, text=col[:30])
            self.preview_tree.column(col, width=100, anchor="center")
        
        for _, row in self.df.head(100).iterrows():
            values = [str(v)[:50] for v in row.values]
            self.preview_tree.insert("", "end", values=values)
    
    def get_filtered_df(self):
        """Return filtered dataframe based on filter criteria"""
        if self.df is None:
            return None
        
        df = self.df.copy()
        
        try:
            start = self.start_entry.get().strip()
            end = self.end_entry.get().strip()
            
            if start and start != "YYYY-MM-DD HH:MM:SS" and "Capture_Time" in df.columns:
                start_dt = pd.to_datetime(start, errors="coerce")
                if pd.notnull(start_dt):
                    df = df[df["Capture_Time"] >= start_dt]
            
            if end and end != "YYYY-MM-DD HH:MM:SS" and "Capture_Time" in df.columns:
                end_dt = pd.to_datetime(end, errors="coerce")
                if pd.notnull(end_dt):
                    df = df[df["Capture_Time"] <= end_dt]
        except Exception as e:
            self.log(f"Date filter error: {e}")
        
        return df
    
    def apply_filters(self):
        """Apply current filters and refresh analysis"""
        self.log("Applying filters...")
        self.show_frequency()
        self.generate_link_graph()
        self.update_stats()
        self.log("Filters applied.")
    
    def clear_filters(self):
        """Clear all filters"""
        self.start_entry.delete(0, tk.END)
        self.start_entry.insert(0, "YYYY-MM-DD HH:MM:SS")
        self.end_entry.delete(0, tk.END)
        self.end_entry.insert(0, "YYYY-MM-DD HH:MM:SS")
        self.search_entry.delete(0, tk.END)
        self.log("Filters cleared.")
        self.apply_filters()
    
    def show_frequency(self):
        """Show frequency analysis of caller-receiver pairs"""
        df = self.get_filtered_df()
        if df is None or df.empty:
            self.log("No data available for frequency analysis.")
            return
        
        try:
            if 'Caller' not in df.columns or 'Receiver' not in df.columns:
                self.log("Caller or Receiver column not found.")
                return
            
            pairs = list(zip(df['Caller'].astype(str), df['Receiver'].astype(str)))
            freq = Counter(pairs)
            
            self.freq_df = pd.DataFrame(
                [(f"{caller} → {receiver}", count) for (caller, receiver), count in freq.most_common(1000)],
                columns=['Pair', 'Frequency']
            )
            
            self.tree.delete(*self.tree.get_children())
            for _, row in self.freq_df.iterrows():
                self.tree.insert("", "end", values=(row['Pair'], row['Frequency']))
            
            self.log(f"Frequency analysis complete. {len(self.freq_df)} unique pairs found.")
            
        except Exception as e:
            self.log(f"Error in frequency analysis: {e}")
    
    def generate_link_graph(self):
        """Generate network graph showing relationships between callers and receivers"""
        df = self.get_filtered_df()
        if df is None or df.empty:
            self.log("No data available for link analysis.")
            return
        
        try:
            if 'Caller' not in df.columns or 'Receiver' not in df.columns:
                self.log("Caller or Receiver column not found.")
                return
            
            # Get parameters
            try:
                min_calls = max(1, int(self.min_calls_var.get()))
            except:
                min_calls = 1
            
            try:
                max_nodes = int(self.max_nodes_var.get())
            except:
                max_nodes = 50
            
            self.log(f"Building link graph (min_calls={min_calls}, max_nodes={max_nodes})...")
            
            # Create graph
            self.link_graph = SimpleGraph()
            
            # Count calls between each pair
            call_counts = defaultdict(int)
            for _, row in df.iterrows():
                caller = str(row['Caller'])
                receiver = str(row['Receiver'])
                if caller and receiver and caller != receiver:
                    key = tuple(sorted([caller, receiver]))
                    call_counts[key] += 1
            
            # Add edges with weights
            for (node1, node2), count in call_counts.items():
                if count >= min_calls:
                    self.link_graph.add_edge(node1, node2, weight=count)
            
            self.log(f"Graph built: {self.link_graph.number_of_nodes()} nodes, {self.link_graph.number_of_edges()} edges")
            
            # Calculate centrality metrics (only for top nodes if graph is large)
            self.link_centrality = {}
            
            if self.link_graph.number_of_nodes() > 0:
                if self.link_graph.number_of_nodes() > 200:
                    self.log("Large graph detected, calculating centrality for top nodes only...")
                    top_nodes = self.link_graph.get_top_nodes(min(200, max_nodes * 2))
                    subgraph = self.link_graph.get_subgraph(top_nodes)
                    self.link_centrality['degree'] = subgraph.degree_centrality()
                    self.link_centrality['pagerank'] = subgraph.pagerank()
                    self.link_graph_display = subgraph
                else:
                    self.link_centrality['degree'] = self.link_graph.degree_centrality()
                    self.link_centrality['pagerank'] = self.link_graph.pagerank()
                    self.link_graph_display = self.link_graph
            
            # Update stats display
            self._update_link_stats()
            
            # Display the graph
            self.display_link_graph()
            
        except Exception as e:
            self.log(f"Error generating link graph: {e}")
            messagebox.showerror("Error", f"Link analysis failed:\n{str(e)}")
    
    def _update_link_stats(self):
        """Update link analysis statistics display"""
        self.link_stats_text.delete(1.0, tk.END)
        
        graph = getattr(self, 'link_graph_display', self.link_graph)
        
        if graph is None or graph.number_of_nodes() == 0:
            self.link_stats_text.insert(tk.END, "No connections found. Try lowering the minimum calls threshold.\n")
            return
        
        self.link_stats_text.insert(tk.END, "=" * 60 + "\n")
        self.link_stats_text.insert(tk.END, "LINK ANALYSIS REPORT\n")
        self.link_stats_text.insert(tk.END, "=" * 60 + "\n\n")
        
        # Basic statistics
        self.link_stats_text.insert(tk.END, f"Total Nodes: {graph.number_of_nodes():,}\n")
        self.link_stats_text.insert(tk.END, f"Total Edges: {graph.number_of_edges():,}\n")
        
        if graph.number_of_edges() > 0 and graph.number_of_nodes() > 1:
            density = (2 * graph.number_of_edges()) / (graph.number_of_nodes() * (graph.number_of_nodes() - 1))
            self.link_stats_text.insert(tk.END, f"Network Density: {density:.6f}\n\n")
        
        # Connected components
        components = graph.connected_components()
        self.link_stats_text.insert(tk.END, f"Connected Components: {len(components)}\n")
        
        if components:
            largest_comp = max(components, key=len)
            self.link_stats_text.insert(tk.END, f"Largest Component Size: {len(largest_comp)} nodes\n\n")
        
        # Top nodes by selected centrality
        centrality_metric = self.centrality_var.get()
        if self.link_centrality and centrality_metric in self.link_centrality:
            centrality = self.link_centrality[centrality_metric]
            top_nodes = sorted(centrality.items(), key=lambda x: x[1], reverse=True)[:15]
            
            self.link_stats_text.insert(tk.END, f"--- TOP 15 NODES BY {centrality_metric.upper()} CENTRALITY ---\n")
            for i, (node, score) in enumerate(top_nodes, 1):
                degree = graph.degree(node) if hasattr(graph, 'degree') else 0
                self.link_stats_text.insert(tk.END, f"{i:2d}. {node}: score={score:.4f} (degree={degree})\n")
        
        self.link_stats_text.insert(tk.END, "\n")
        
        # Strongest connections
        if graph.number_of_edges() > 0:
            edges_with_weight = graph.get_edges_with_weights()
            top_edges = sorted(edges_with_weight, key=lambda x: x[2], reverse=True)[:15]
            
            self.link_stats_text.insert(tk.END, "--- STRONGEST CONNECTIONS ---\n")
            for u, v, weight in top_edges[:10]:
                self.link_stats_text.insert(tk.END, f"{u} ⟷ {v}: {weight} calls\n")
    
    def _simple_spring_layout(self, graph, iterations=30, k=1.5):
        """Simple spring layout algorithm optimized for larger graphs"""
        import random
        
        nodes = list(graph.nodes)
        n = len(nodes)
        
        if n == 0:
            return {}
        
        if n == 1:
            return {nodes[0]: [0, 0]}
        
        # Initialize positions randomly within a range
        pos = {node: [random.uniform(-2, 2), random.uniform(-2, 2)] for node in nodes}
        
        # Adjust k based on graph size
        k = k * (1.0 / (n ** 0.5)) if n > 0 else 1
        
        # Cooling schedule
        temp = 1.0
        cooling = 0.95
        
        for iteration in range(iterations):
            # Calculate forces
            displacements = {node: [0.0, 0.0] for node in nodes}
            
            # Repulsive forces between all pairs
            for i, u in enumerate(nodes):
                for v in nodes[i+1:]:
                    dx = pos[u][0] - pos[v][0]
                    dy = pos[u][1] - pos[v][1]
                    dist = max((dx*dx + dy*dy) ** 0.5, 0.01)
                    
                    # Repulsive force (inverse square)
                    force = k * k / (dist * dist)
                    fx = force * dx / dist
                    fy = force * dy / dist
                    
                    displacements[u][0] += fx
                    displacements[u][1] += fy
                    displacements[v][0] -= fx
                    displacements[v][1] -= fy
            
            # Attractive forces for connected nodes
            for u, v, weight in graph.get_edges_with_weights():
                dx = pos[u][0] - pos[v][0]
                dy = pos[u][1] - pos[v][1]
                dist = max((dx*dx + dy*dy) ** 0.5, 0.01)
                
                # Attractive force (spring)
                force = (dist * dist) / (k * weight)
                fx = force * dx / dist
                fy = force * dy / dist
                
                displacements[u][0] -= fx
                displacements[u][1] -= fy
                displacements[v][0] += fx
                displacements[v][1] += fy
            
            # Update positions with cooling
            for node in nodes:
                disp_mag = (displacements[node][0]**2 + displacements[node][1]**2) ** 0.5
                if disp_mag > 0:
                    limit = min(temp, 2.0)
                    pos[node][0] += (displacements[node][0] / disp_mag) * limit
                    pos[node][1] += (displacements[node][1] / disp_mag) * limit
                    
                    # Keep within bounds
                    pos[node][0] = max(-5, min(5, pos[node][0]))
                    pos[node][1] = max(-5, min(5, pos[node][1]))
            
            # Cool down
            temp *= cooling
        
        return pos
    
    def display_link_graph(self):
        """Display the link graph in a new matplotlib window"""
        graph = getattr(self, 'link_graph_display', self.link_graph)
        
        if graph is None or graph.number_of_nodes() == 0:
            messagebox.showwarning("Warning", "No graph to display. Generate link graph first.")
            return
        
        # Limit graph size for display
        max_display_nodes = 100
        if graph.number_of_nodes() > max_display_nodes:
            self.log(f"Graph has {graph.number_of_nodes()} nodes, displaying top {max_display_nodes}...")
            top_nodes = graph.get_top_nodes(max_display_nodes)
            display_graph = graph.get_subgraph(top_nodes)
        else:
            display_graph = graph
        
        if display_graph.number_of_nodes() == 0:
            messagebox.showwarning("Warning", "No nodes to display after filtering.")
            return
        
        try:
            # Create figure with appropriate size
            figsize = min(14, max(8, display_graph.number_of_nodes() / 10))
            fig, ax = plt.subplots(1, 1, figsize=(figsize, figsize))
            fig.patch.set_facecolor('#2E3440')
            ax.set_facecolor('#2E3440')
            
            # Create positions
            self.log("Computing layout...")
            pos = self._simple_spring_layout(display_graph, iterations=40)
            
            # Get centrality for node sizing
            centrality_metric = self.centrality_var.get()
            if self.link_centrality and centrality_metric in self.link_centrality:
                centrality = self.link_centrality[centrality_metric]
                node_sizes = []
                for node in display_graph.nodes:
                    score = centrality.get(node, 0.1)
                    size = score * 2000 + 300
                    node_sizes.append(min(size, 2000))
            else:
                degrees = display_graph.degrees()
                node_sizes = [min(degrees.get(node, 1) * 150 + 200, 2000) for node in display_graph.nodes]
            
            # Node colors based on degree
            degrees = display_graph.degrees()
            max_degree = max(degrees.values()) if degrees else 1
            node_colors = [degrees.get(node, 0) / max_degree for node in display_graph.nodes]
            
            # Draw edges
            self.log("Drawing edges...")
            for u, v, weight in display_graph.get_edges_with_weights():
                if u in pos and v in pos:
                    max_weight = max([w for _, _, w in display_graph.get_edges_with_weights()]) or 1
                    line_width = (weight / max_weight) * 2 + 0.5
                    ax.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], 
                           color='#81A1C1', alpha=0.5, linewidth=min(line_width, 3))
            
            # Draw nodes
            self.log("Drawing nodes...")
            scatter = ax.scatter([pos[node][0] for node in display_graph.nodes],
                                 [pos[node][1] for node in display_graph.nodes],
                                 s=node_sizes, c=node_colors, cmap=plt.cm.YlOrRd, 
                                 alpha=0.9, edgecolors='white', linewidth=0.5)
            
            # Add colorbar
            plt.colorbar(scatter, ax=ax, label='Normalized Degree')
            
            # Draw labels for important nodes (limited to avoid clutter)
            if self.show_labels_var.get() and display_graph.number_of_nodes() <= 50:
                degrees_dict = display_graph.degrees()
                if degrees_dict:
                    threshold = sorted(degrees_dict.values(), reverse=True)[:min(15, len(degrees_dict))][-1] if degrees_dict else 0
                    important_nodes = [node for node in display_graph.nodes if degrees_dict.get(node, 0) >= threshold]
                    
                    for node in important_nodes:
                        if node in pos:
                            ax.annotate(str(node)[:12], (pos[node][0], pos[node][1]), 
                                       fontsize=8, color='white', ha='center', va='center',
                                       bbox=dict(boxstyle="round,pad=0.3", facecolor='black', alpha=0.7))
            
            # Set title
            title = f"Call Network Graph - {centrality_metric.upper()} Centrality\n"
            title += f"Nodes: {display_graph.number_of_nodes()}, Edges: {display_graph.number_of_edges()}"
            if display_graph.number_of_nodes() < graph.number_of_nodes():
                title += f"\n(Showing top {display_graph.number_of_nodes()} of {graph.number_of_nodes()} nodes)"
            ax.set_title(title, fontsize=12, color='white', pad=20)
            
            # Remove axes
            ax.set_xticks([])
            ax.set_yticks([])
            
            plt.tight_layout()
            plt.show()
            
            self.log("Graph displayed successfully.")
            
        except Exception as e:
            self.log(f"Error displaying graph: {e}")
            messagebox.showerror("Error", f"Failed to display graph:\n{str(e)}\n\nTry increasing 'Min Calls' filter or reducing 'Max Nodes'.")
    
    def show_link_analysis(self):
        """Show link analysis results"""
        if self.link_graph is None or self.link_graph.number_of_nodes() == 0:
            self.generate_link_graph()
        else:
            self.display_link_graph()
            self._update_link_stats()
    
    def export_link_graph(self):
        """Export the link graph as an image"""
        graph = getattr(self, 'link_graph_display', self.link_graph)
        
        if graph is None or graph.number_of_nodes() == 0:
            messagebox.showwarning("Warning", "No graph to export. Generate link graph first.")
            return
        
        file_path = filedialog.asksaveasfilename(
            defaultextension=".png",
            filetypes=[("PNG Image", "*.png"), ("PDF Document", "*.pdf"), ("All files", "*.*")]
        )
        
        if not file_path:
            return
        
        try:
            fig, ax = plt.subplots(1, 1, figsize=(16, 12))
            fig.patch.set_facecolor('#2E3440')
            ax.set_facecolor('#2E3440')
            
            pos = self._simple_spring_layout(graph, iterations=50)
            
            # Draw edges
            for u, v, weight in graph.get_edges_with_weights():
                if u in pos and v in pos:
                    max_weight = max([w for _, _, w in graph.get_edges_with_weights()]) or 1
                    line_width = (weight / max_weight) * 2 + 0.5
                    ax.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]], 
                           color='#81A1C1', alpha=0.5, linewidth=line_width)
            
            # Draw nodes
            degrees = graph.degrees()
            max_degree = max(degrees.values()) if degrees else 1
            node_colors = [degrees.get(node, 0) / max_degree for node in graph.nodes]
            node_sizes = [min(degrees.get(node, 1) * 100 + 100, 1500) for node in graph.nodes]
            
            ax.scatter([pos[node][0] for node in graph.nodes],
                      [pos[node][1] for node in graph.nodes],
                      s=node_sizes, c=node_colors, cmap=plt.cm.YlOrRd, alpha=0.9)
            
            ax.set_title(f"Call Network Graph", fontsize=14, color='white', pad=20)
            ax.set_xticks([])
            ax.set_yticks([])
            
            plt.tight_layout()
            plt.savefig(file_path, dpi=150, bbox_inches='tight', facecolor='#2E3440')
            plt.close()
            
            messagebox.showinfo("Success", f"Graph exported to {os.path.basename(file_path)}")
            self.log(f"Link graph exported to {file_path}")
            
        except Exception as e:
            self.log(f"Export error: {e}")
            messagebox.showerror("Error", f"Failed to export graph:\n{str(e)}")
    
    def generate_map(self):
        """Generate interactive map of calls"""
        df = self.get_filtered_df()
        if df is None or df.empty:
            self.log("No data available for map generation.")
            messagebox.showwarning("Warning", "No data available for map generation!")
            return
        
        try:
            required = ['CallerLat', 'CallerLon', 'ReceiverLat', 'ReceiverLon']
            missing = [c for c in required if c not in df.columns]
            if missing:
                self.log(f"Missing coordinates columns: {missing}")
                messagebox.showwarning("Warning", f"Missing columns: {missing}")
                return
            
            df_clean = df.dropna(subset=required)
            if df_clean.empty:
                self.log("No valid coordinates found.")
                return
            
            all_lats = pd.concat([df_clean['CallerLat'], df_clean['ReceiverLat']])
            all_lons = pd.concat([df_clean['CallerLon'], df_clean['ReceiverLon']])
            
            center_lat = all_lats.mean()
            center_lon = all_lons.mean()
            
            cdr_map = folium.Map(location=[center_lat, center_lon], zoom_start=6, tiles="OpenStreetMap")
            
            max_records = min(500, len(df_clean))
            sample_df = df_clean.head(max_records)
            
            call_count = 0
            for _, row in sample_df.iterrows():
                try:
                    caller_lat = float(row['CallerLat'])
                    caller_lon = float(row['CallerLon'])
                    receiver_lat = float(row['ReceiverLat'])
                    receiver_lon = float(row['ReceiverLon'])
                    
                    folium.CircleMarker([caller_lat, caller_lon], radius=4, color='blue', 
                                       fill=True, fill_color='blue').add_to(cdr_map)
                    folium.CircleMarker([receiver_lat, receiver_lon], radius=4, color='red', 
                                       fill=True, fill_color='red').add_to(cdr_map)
                    folium.PolyLine([(caller_lat, caller_lon), (receiver_lat, receiver_lon)], 
                                   color='green', weight=1).add_to(cdr_map)
                    call_count += 1
                except:
                    continue
            
            self.map_file = os.path.abspath("cdr_map.html")
            cdr_map.save(self.map_file)
            webbrowser.open("file://" + self.map_file)
            self.log(f"Map generated with {call_count} calls displayed.")
            
        except Exception as e:
            self.log(f"Error generating map: {e}")
            messagebox.showerror("Error", f"Failed to generate map:\n{str(e)}")
    
    def advanced_analysis(self):
        """Perform advanced statistical analysis"""
        df = self.get_filtered_df()
        if df is None or df.empty:
            messagebox.showwarning("Warning", "No data available for analysis!")
            return
        
        try:
            popup = tk.Toplevel(self.root)
            popup.title("Advanced Analysis Results")
            popup.geometry("800x600")
            popup.configure(bg="#2E3440")
            
            text = tk.Text(popup, wrap="word", bg="#2E3440", fg="#ECEFF4", font=("Consolas", 10))
            scrollbar = ttk.Scrollbar(popup, orient="vertical", command=text.yview)
            text.configure(yscrollcommand=scrollbar.set)
            
            text.pack(side="left", expand=True, fill="both", padx=10, pady=10)
            scrollbar.pack(side="right", fill="y")
            
            text.insert(tk.END, "=" * 60 + "\nADVANCED CDR ANALYSIS REPORT\n" + "=" * 60 + "\n\n")
            
            if 'Duration' in df.columns:
                duration = pd.to_numeric(df['Duration'], errors='coerce').dropna()
                if not duration.empty:
                    text.insert(tk.END, "--- CALL DURATION ANALYSIS ---\n")
                    text.insert(tk.END, f"Total Calls: {len(duration):,}\n")
                    text.insert(tk.END, f"Mean Duration: {duration.mean():.2f} seconds\n")
                    text.insert(tk.END, f"Median Duration: {duration.median():.2f} seconds\n")
                    text.insert(tk.END, f"Max Duration: {duration.max():.2f} seconds\n\n")
            
            if 'Caller' in df.columns:
                top_callers = df['Caller'].value_counts().head(10)
                text.insert(tk.END, "--- TOP 10 CALLERS ---\n")
                for i, (caller, count) in enumerate(top_callers.items(), 1):
                    text.insert(tk.END, f"{i:2d}. {caller}: {count:,} calls\n")
            
        except Exception as e:
            messagebox.showerror("Error", f"Advanced analysis failed:\n{str(e)}")
    
    def keyword_search(self):
        """Search for keyword in dataframe"""
        df = self.get_filtered_df()
        if df is None or df.empty:
            messagebox.showwarning("Warning", "No data available!")
            return
        
        keyword = self.search_entry.get().strip()
        if not keyword:
            messagebox.showwarning("Warning", "Enter a keyword to search!")
            return
        
        try:
            mask = df.astype(str).apply(lambda x: x.str.contains(keyword, case=False, na=False)).any(axis=1)
            matches = df[mask]
            
            if not matches.empty:
                self.log(f"Found {len(matches)} matches for '{keyword}'")
                popup = tk.Toplevel(self.root)
                popup.title(f"Search Results: {keyword}")
                popup.geometry("800x400")
                text = tk.Text(popup, wrap="word", bg="#2E3440", fg="#ECEFF4")
                text.pack(expand=True, fill="both")
                text.insert(tk.END, matches.head(100).to_string())
            else:
                self.log(f"No matches found for '{keyword}'.")
                
        except Exception as e:
            self.log(f"Keyword search error: {e}")
    
    def export_results(self):
        """Export frequency analysis results"""
        if self.freq_df is None or self.freq_df.empty:
            messagebox.showwarning("Warning", "No frequency results to export!")
            return
        
        file_path = filedialog.asksaveasfilename(defaultextension=".xlsx",
                                                 filetypes=[("Excel files", "*.xlsx"), ("CSV files", "*.csv")])
        if not file_path:
            return
        
        try:
            if file_path.endswith(".csv"):
                self.freq_df.to_csv(file_path, index=False)
            else:
                self.freq_df.to_excel(file_path, index=False)
            messagebox.showinfo("Success", f"Results exported to {os.path.basename(file_path)}")
            self.log(f"Results exported to {file_path}")
        except Exception as e:
            messagebox.showerror("Error", f"Failed to export results:\n{str(e)}")
    
    def export_map_png(self):
        """Export map as PNG image"""
        if not self.map_file or not os.path.exists(self.map_file):
            messagebox.showwarning("Warning", "Generate the map first!")
            return
        
        if ChromeDriverManager is None:
            messagebox.showerror("Error", "Selenium webdriver-manager not installed.")
            return
        
        try:
            self.log("Exporting map as PNG...")
            options = Options()
            options.add_argument("--headless")
            options.add_argument("--window-size=1200x800")
            driver = webdriver.Chrome(service=Service(ChromeDriverManager().install()), options=options)
            driver.get("file://" + self.map_file)
            png_data = driver.get_screenshot_as_png()
            driver.quit()
            
            file_path = filedialog.asksaveasfilename(defaultextension=".png", filetypes=[("PNG Image", "*.png")])
            if file_path:
                image = Image.open(io.BytesIO(png_data))
                image.save(file_path)
                self.log(f"Map exported as PNG to {file_path}")
        except Exception as e:
            self.log(f"Export error: {e}")
    
    def bts_clustering(self):
        """Analyze BTS clustering"""
        df = self.get_filtered_df()
        if df is None or df.empty:
            messagebox.showwarning("Warning", "No data available!")
            return
        
        bts_col = None
        for col in ['BTS', 'Base_Station_Position', 'Base_Station']:
            if col in df.columns:
                bts_col = col
                break
        
        if bts_col is None:
            messagebox.showwarning("Warning", "No BTS column found!")
            return
        
        try:
            bts_counts = df[bts_col].value_counts()
            popup = tk.Toplevel(self.root)
            popup.title("BTS Clustering Analysis")
            popup.geometry("500x400")
            text = tk.Text(popup, wrap="word", bg="#2E3440", fg="#ECEFF4")
            text.pack(expand=True, fill="both")
            text.insert(tk.END, "BTS CLUSTERING ANALYSIS\n" + "=" * 50 + "\n\n")
            text.insert(tk.END, f"Total unique BTS: {len(bts_counts)}\n")
            text.insert(tk.END, f"Total calls: {bts_counts.sum():,}\n\n")
            text.insert(tk.END, "--- Top BTS by Call Volume ---\n")
            for i, (bts, count) in enumerate(bts_counts.head(20).items(), 1):
                text.insert(tk.END, f"{i:2d}. {str(bts)[:30]}: {count:,} calls\n")
            self.log("BTS clustering complete.")
        except Exception as e:
            self.log(f"BTS clustering error: {e}")
    
    def anomaly_detection(self):
        """Detect anomalies in call patterns"""
        df = self.get_filtered_df()
        if df is None or df.empty:
            messagebox.showwarning("Warning", "No data available!")
            return
        
        popup = tk.Toplevel(self.root)
        popup.title("Anomaly Detection Results")
        popup.geometry("700x500")
        text = tk.Text(popup, wrap="word", bg="#2E3440", fg="#ECEFF4")
        text.pack(expand=True, fill="both")
        
        text.insert(tk.END, "ANOMALY DETECTION REPORT\n" + "=" * 60 + "\n\n")
        
        if 'Caller' in df.columns:
            caller_counts = df['Caller'].value_counts()
            mean_calls = caller_counts.mean()
            threshold = mean_calls + 3 * caller_counts.std()
            high_frequency = caller_counts[caller_counts > threshold]
            if not high_frequency.empty:
                text.insert(tk.END, "⚠️ UNUSUALLY HIGH CALL FREQUENCY:\n")
                for caller, count in high_frequency.head(10).items():
                    text.insert(tk.END, f"   {caller}: {count} calls\n")
        
        self.log("Anomaly detection complete.")
    
    def analyze_record(self, event):
        """Analyze selected record from preview"""
        selected_item = self.preview_tree.selection()
        if not selected_item:
            return
        
        try:
            values = self.preview_tree.item(selected_item[0], "values")
            if self.df is None:
                return
            
            record = {}
            for i, col in enumerate(self.df.columns):
                if i < len(values):
                    record[col] = values[i]
            
            caller = record.get("Caller", "Unknown")
            receiver = record.get("Receiver", "Unknown")
            
            self.log(f"Analyzing record: {caller} → {receiver}")
            
            popup = tk.Toplevel(self.root)
            popup.title(f"Record Analysis: {caller} → {receiver}")
            popup.geometry("600x500")
            popup.configure(bg="#2E3440")
            
            text = tk.Text(popup, wrap="word", bg="#2E3440", fg="#ECEFF4")
            text.pack(expand=True, fill="both", padx=10, pady=10)
            
            text.insert(tk.END, "=" * 50 + "\nRECORD ANALYSIS\n" + "=" * 50 + "\n\n")
            text.insert(tk.END, f"Caller: {caller}\nReceiver: {receiver}\n")
            
            if 'Caller' in self.df.columns and 'Receiver' in self.df.columns:
                pair_count = len(self.df[(self.df["Caller"].astype(str) == str(caller)) & 
                                         (self.df["Receiver"].astype(str) == str(receiver))])
                text.insert(tk.END, f"Total communications: {pair_count}\n\n")
            
            text.insert(tk.END, "--- All Fields ---\n")
            for key, value in record.items():
                if value and str(value) != 'nan':
                    text.insert(tk.END, f"{key}: {value}\n")
                    
        except Exception as e:
            self.log(f"Error analyzing record: {e}")
    
    # --- Live Feed Functions ---
    def start_live_feed(self, host="127.0.0.1", port=9999):
        """Start live feed listener"""
        if self.live_feed_running:
            self.log("Live feed already running.")
            return
        
        self.live_feed_running = True
        self.log(f"Starting live feed listener on {host}:{port}...")
        
        self.live_thread = threading.Thread(target=self._live_feed_listener, args=(host, port), daemon=True)
        self.live_thread.start()
        
        messagebox.showinfo("Live Feed", f"Live feed listening on {host}:{port}")
    
    def stop_live_feed(self):
        """Stop live feed listener"""
        self.live_feed_running = False
        if self.live_socket:
            try:
                self.live_socket.close()
            except:
                pass
        self.log("Live feed stopped.")
    
    def _live_feed_listener(self, host, port):
        """Background thread for live feed"""
        try:
            self.live_socket = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            self.live_socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self.live_socket.bind((host, port))
            self.live_socket.listen(5)
            self.live_socket.settimeout(1)
            
            while self.live_feed_running:
                try:
                    conn, addr = self.live_socket.accept()
                    conn.settimeout(5)
                    data = conn.recv(8192).decode("utf-8")
                    
                    if data:
                        for line in data.strip().split("\n"):
                            self._process_live_record(line.strip())
                    conn.close()
                except socket.timeout:
                    continue
                except Exception as e:
                    if self.live_feed_running:
                        self.log(f"Live feed error: {e}")
                    continue
        except Exception as e:
            self.log(f"Live feed listener error: {e}")
        finally:
            self.live_feed_running = False
    
    def _process_live_record(self, data):
        """Process a single live feed record"""
        if not data:
            return
        
        try:
            fields = data.split(",")
            if len(fields) >= 10:
                new_record = {
                    "Caller": fields[0].strip(),
                    "Receiver": fields[1].strip(),
                    "Duration": int(fields[2]) if fields[2].isdigit() else 0,
                    "Capture_Time": pd.to_datetime(fields[3], errors="coerce") if len(fields) > 3 else datetime.now(),
                    "BTS": fields[4].strip() if len(fields) > 4 else "Unknown",
                    "IMEI": fields[5].strip() if len(fields) > 5 else "Unknown",
                    "CallerLat": float(fields[6]) if len(fields) > 6 else 0,
                    "CallerLon": float(fields[7]) if len(fields) > 7 else 0,
                    "ReceiverLat": float(fields[8]) if len(fields) > 8 else 0,
                    "ReceiverLon": float(fields[9]) if len(fields) > 9 else 0
                }
                
                if self.df is None:
                    self.df = pd.DataFrame([new_record])
                else:
                    self.df = pd.concat([self.df, pd.DataFrame([new_record])], ignore_index=True)
                
                self.root.after(0, self._update_after_live_record, new_record)
                
        except Exception as e:
            self.log(f"Error parsing live record: {e}")
    
    def _update_after_live_record(self, new_record):
        """Update UI after receiving live record"""
        self.log(f"Live CDR received: {new_record['Caller']} → {new_record['Receiver']}")
        
        if self.preview_tree["columns"]:
            values = [new_record.get(col, "") for col in self.preview_tree["columns"]]
            self.preview_tree.insert("", 0, values=values)
            if len(self.preview_tree.get_children()) > 100:
                last_item = self.preview_tree.get_children()[-1]
                self.preview_tree.delete(last_item)
        
        self.show_frequency()
        self.generate_link_graph()
        self.update_stats()
    
    def show_about(self):
        """Show about dialog"""
        about_text = """
CDR Pattern Analyzer v3.1 - Optimized Link Analysis

A comprehensive tool for analyzing Call Detail Records (CDR) with:

✨ Features:
- File loading (CSV/Excel)
- Frequency analysis
- LINK ANALYSIS with large graph support
- Interactive mapping
- Advanced statistical analysis
- BTS clustering
- Anomaly detection
- Live feed capability

🔗 Optimizations for Large Graphs:
- Automatic node limit (50-100 nodes for display)
- Adjustable minimum calls threshold
- Subgraph sampling for large networks
- Optimized spring layout algorithm
- Centrality metrics for top nodes only

💡 Tips:
- If graph is too large, increase "Min Calls" filter
- Adjust "Max Nodes to Display" to control graph size
- Enable "Sample Mode" for large datasets
        """
        messagebox.showinfo("About CDR Pattern Analyzer", about_text)


def main():
    root = tk.Tk()
    app = CDRAnalyzerApp(root)
    root.mainloop()


if __name__ == "__main__":
    main()