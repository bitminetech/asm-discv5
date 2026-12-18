import Proofs.Discv5ShellOpenARM64WindowsEndpointEntry

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellEndpoint (Sockaddr reference_words)
open Discv5.ShellEndpoint.ARM64 (fields readEndpoint)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.ENREndpoint (Endpoint)

structure EndpointInput (s u : State) : Prop where
  pc : u.pc = endpointBase s.pc
  link : continuation u = pcAt s.pc 88
  source : u.readReg64 .x0 = (scratch s).address
  dest : u.readReg64 .x1 = (eventStorage s).base + 24#64

theorem endpointName (args : EndpointInput s u) (bytes : NameBytes s c)
    (memory : NameMemory s u c) {addr : Sockaddr} (valid : LocalAddress ep addr)
    (reply : c.replies.name = .ok addr) :
    Discv5.ShellEndpoint.reference (fields .windows u) = Discv5.ShellEndpoint.reference addr := by
  obtain ⟨m, mem⟩ := memory
  obtain ⟨tag, high, low, four, six⟩ := bytes addr reply m
  have cases : addr.family = 2#16 ∨ addr.family = 10#16 := by
    rw [valid.1]
    split <;> simp
  rw [reference_words, reference_words]
  unfold fields Discv5.ShellEndpoint.ARM64.familyTag Discv5.ShellEndpoint.ARM64.family
    Discv5.ShellEndpoint.ARM64.input
  rw [args.source]
  rw [← mem] at tag high low four six
  rcases cases with ipv4 | ipv6
  · simp [tag, high, low, (four ipv4).1, ipv4, Discv5.ShellEndpoint.udpPort]
  · obtain ⟨lo, hi, _⟩ := six ipv6
    simp [tag, high, low, lo, hi, ipv6, Discv5.ShellEndpoint.ARM64.inet6,
      Discv5.ShellEndpoint.udpPort, Discv5.ShellEndpoint.ipv4Mapped]

def withEndpoint (v : Surface) (address : Endpoint) : Surface
  | .port => address.port
  | .family => address.family
  | .low => address.low
  | .high => address.high
  | cell => v cell

def DataRegion (s : State) := (eventStorage s).base + 24#64

theorem data_inside (e : Entry ep s) {a : Address} (hit : Within (DataRegion s) 32 a) :
    (eventStorage s).Contains a := by
  obtain ⟨k, hk, rfl⟩ := hit
  exact offset_span (e.regions (eventStorage s) (by simp [writableRegions]))
    (off := 24) (width := 32) (of_decide_eq_true rfl) k hk

theorem data_away (e : Entry ep s) {cell : Cell} (early : cell.offset < 24) {j : Nat}
    (fit : j < 8) : ¬ Within (DataRegion s) 32 (cell.addr s + BitVec.ofNat 64 j) := by
  intro inside
  by_cases ctx : cell.inContext
  · have here := cell.within e fit
    rw [Cell.region, if_pos ctx] at here
    exact e.outputsApart _ here (data_inside e inside)
  · obtain ⟨k, hk, eq⟩ := inside
    rw [Cell.addr, Cell.region, if_neg ctx, DataRegion, BitVec.add_assoc,
      BitVec.add_assoc, ← BitVec.ofNat_add, ← show BitVec.ofNat 64 24 = 24#64 from rfl,
      ← BitVec.ofNat_add] at eq
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at same
    have pos : cell.offset + 8 ≤ 24 := by
      cases cell <;> simp [Cell.offset] at early ⊢
    omega

theorem surfaceAfter (e : Entry ep s) (w : Working s u v) (addr : Endpoint)
    (result : readEndpoint z.mem (DataRegion s) = addr)
    (outside : ∀ a, ¬ Within (DataRegion s) 32 a → z.mem.cells a = u.mem.cells a) :
    inspect s z = withEndpoint v addr := by
  have unchanged (cell : Cell) (early : cell.offset < 24) : inspect s z cell = v cell := by
    rw [← w.surface]
    exact Discv5.ENREndpoint.ARM64.read64_same _ (fun j hj => outside _ (data_away e early hj))
  subst addr
  funext cell
  cases cell
  · exact unchanged .fd (by decide)
  · exact unchanged .life (by decide)
  · exact unchanged .tag (by decide)
  · exact unchanged .size (by decide)
  · exact unchanged .kind (by decide)
  · exact unchanged .error (by decide)
  · rfl
  all_goals
    simp only [inspect, Cell.addr, Cell.region, Cell.inContext, Cell.offset,
      Bool.false_eq_true, ↓reduceIte, withEndpoint, readEndpoint, DataRegion, BitVec.add_assoc]
    rfl

end Discv5.ShellOpen.ARM64.Windows
