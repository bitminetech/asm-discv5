import Proofs.Discv5ShellOpenRISCV64LinuxWords
import Proofs.Discv5ShellOpenLinux

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

open Discv5.ShellSockaddr.RISCV64.Linux (writeRAM_outside)

inductive Cell
  | fd | tag | size | kind | error | port | family | low | high
  deriving DecidableEq

def Cell.offset : Cell → Nat
  | .fd | .size => 0
  | .tag | .kind => 8
  | .error => 16
  | .port => 24
  | .family => 32
  | .low => 40
  | .high => 48

def Cell.inContext : Cell → Bool
  | .fd | .tag => true
  | _ => false

def Cell.region (s : Machine) (i : Cell) : Region :=
  if i.inContext then context s else eventStorage s

def Cell.addr (s : Machine) (i : Cell) : Address :=
  (i.region s).base + BitVec.ofNat 64 i.offset

abbrev Surface := Cell → Address

def putCell (v : Surface) (i : Cell) (x : Address) : Surface :=
  fun j => if j = i then x else v j

def inspect (place : Placement) (s u : Machine) : Surface :=
  fun i => mappedBytes (memoryView place u) (i.addr s) 8

def Tail (place : Placement) (s t : Machine) : Prop :=
  ∀ i : Nat, 16 ≤ i → i < 64 →
    let a := (place.backing ((context s).base + BitVec.ofNat 64 i)).toNat
    t.mem[a]? = s.mem[a]?

variable {ep : UDPEndpoint} {place : Placement} {s t u : Machine} {v : Surface}

theorem Cell.writable (s : Machine) (i : Cell) : i.region s ∈ writableRegions s := by
  unfold region
  split <;> simp [writableRegions]

theorem Cell.fits (s : Machine) (i : Cell) : i.offset + 8 ≤ (i.region s).size := by
  cases i <;> exact of_decide_eq_true rfl

theorem Cell.within (e : Entry place ep s) (i : Cell) {j : Nat} (hj : j < 8) :
    (i.region s).Contains (i.addr s + BitVec.ofNat 64 j) :=
  region_span (e.valid (i.region s) (by simp [i.writable])) (i.fits s) j hj

theorem Cell.off_stack (e : Entry place ep s) (i : Cell) (a : Address)
    (inside : (frame s).Contains a) : ¬ (i.region s).Contains a := by
  unfold region
  split
  · exact e.stackApart a inside
  · exact e.distinctScratch a inside

theorem Cell.separate (e : Entry place ep s) {i k : Cell} (ne : i ≠ k)
    {j l : Nat} (hj : j < 8) (hl : l < 8) :
    i.addr s + BitVec.ofNat 64 j ≠ k.addr s + BitVec.ofNat 64 l := by
  intro same
  have pi := i.within e hj
  have pk := k.within e hl
  by_cases matchRegion : i.inContext = k.inContext
  · have reg : i.region s = k.region s := by simp [region, matchRegion]
    have vi := i.fits s
    have vk := k.fits s
    have limit (m : Cell) : (m.region s).size ≤ 64 := by
      unfold region
      split <;> exact of_decide_eq_true rfl
    have li := limit i
    have lk := limit k
    rw [Cell.addr, Cell.addr, reg, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
    have eq := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp same)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.offset + j < 2^64),
      Nat.mod_eq_of_lt (by omega : k.offset + l < 2^64)] at eq
    have gap : i.offset + 8 ≤ k.offset ∨ k.offset + 8 ≤ i.offset := by
      clear eq vi vk pi pk li lk same reg
      cases i <;> cases k <;> first | exact of_decide_eq_true rfl | contradiction | exact (matchRegion rfl).elim
    omega
  · rw [same] at pi
    unfold region at pi pk
    split at pi <;> split at pk
    · exact (matchRegion (by simp_all)).elim
    · exact e.contextApart _ pi pk
    · exact e.contextApart _ pk pi
    · exact (matchRegion (by simp_all)).elim

theorem tail_outside (e : Entry place ep s) (k : Cell) {i : Nat} (lo : 16 ≤ i) (hi : i < 64)
    {j : Nat} (hj : j < 8) :
    (context s).base + BitVec.ofNat 64 i ≠ k.addr s + BitVec.ofNat 64 j := by
  intro same
  have inside := offset_in_region
    (e.valid (context s) (by simp [writableRegions])) hi
  rw [same] at inside
  have pk := k.within e hj
  by_cases c : k.inContext
  · have bound : k.offset ≤ 8 := by cases k <;> first | exact of_decide_eq_true rfl | contradiction
    rw [Cell.addr, Cell.region, if_pos c, BitVec.add_assoc, ← BitVec.ofNat_add] at same
    have eq := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp same)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : k.offset + j < 2^64)] at eq
    omega
  · rw [Cell.region, if_neg c] at pk
    exact e.contextApart _ inside pk

theorem Cell.grant (e : Entry place ep s) (i : Cell) :
    StoreGranted s (some (i.addr s, 8)) := by
  apply writeGrant e (i.writable s) (by decide) _ _ (i.fits s)
  · apply e.loanAlignment
    unfold region
    split <;> simp
  · cases i <;> decide

theorem store_other (e : Entry place ep s) {target address : Address} {width : Nat}
    {stored : BitVec (8 * width)} (sizes : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (grant : StoreGranted s (some (target, width)))
    (inside : inRegions (writableRegions s) address)
    (away : ∀ j < width, address ≠ target + BitVec.ofNat 64 j)
    (mem : u.mem = (writeRAM t (place.backing target) width stored).mem) :
    u.mem[(place.backing address).toNat]? = t.mem[(place.backing address).toNat]? := by
  rw [mem]
  apply writeRAM_outside
  intro j hj
  have access := grant target width rfl
  rw [← e.contiguous target width sizes (.inr (.inr ⟨access.1,
    fun k hk => by obtain ⟨r, member, ok⟩ := access.2 k hk; exact ⟨r, by simp [member], ok⟩⟩)) j hj]
  exact e.scratchAliases _ _ inside (access.2 j hj) (away j hj)

theorem Tail.same (tail : Tail place s t) (mem : u.mem = t.mem) : Tail place s u := by
  intro i lo hi
  rw [mem]
  exact tail i lo hi

theorem Tail.frameStore (e : Entry place ep s) (tail : Tail place s t) {target : Address}
    {width : Nat} {stored : BitVec (8 * width)}
    (sizes : width = 1 ∨ width = 2 ∨ width = 4 ∨ width = 8)
    (grant : StoreGranted s (some (target, width))) (stack : Span (frame s) target width)
    (mem : u.mem = (writeRAM t (place.backing target) width stored).mem) : Tail place s u := by
  intro i lo hi
  have cell := offset_in_region (e.valid (context s) (by simp [writableRegions])) hi
  refine (store_other e sizes grant ⟨context s, by simp [writableRegions], cell⟩ ?_ mem).trans (tail i lo hi)
  intro j hj alias
  exact e.stackApart _ (stack j hj) (alias ▸ cell)

theorem inspectWrite (e : Entry place ep s) (view : inspect place s t = v) (i : Cell)
    (x : Address) (mem : u.mem = (writeRAM t (place.backing (i.addr s)) 8 x).mem) :
    inspect place s u = putCell v i x := by
  funext j
  unfold putCell
  split
  · subst j
    exact writeWord e (i.grant e) mem
  · rename_i ne
    exact WordAt.otherWrite e (i.grant e) (show WordAt place t (j.addr s) (v j) from congrFun view j)
      (fun _ h => ⟨_, j.writable s, j.within e h⟩)
      (fun _ h _ k => Cell.separate e ne h k) mem

theorem Tail.cell (e : Entry place ep s) (tail : Tail place s t) (i : Cell)
    {x : Address} (mem : u.mem = (writeRAM t (place.backing (i.addr s)) 8 x).mem) : Tail place s u := by
  intro j lo hi
  have cell := offset_in_region (e.valid (context s) (by simp [writableRegions])) hi
  exact (store_other e (by simp) (i.grant e) ⟨context s, by simp [writableRegions], cell⟩
    (fun _ fit => tail_outside e i lo hi fit) mem).trans (tail j lo hi)

def initialized (ep : UDPEndpoint) : Surface
  | .fd => -1
  | .tag => (family ep).toBitVec
  | .size => 56
  | .kind => 6
  | _ => 0

def resultView (ep : UDPEndpoint) (out : Output) : Surface
  | .fd => out.context.slot
  | .tag => (family ep).toBitVec
  | .size => out.size
  | .kind => out.kind
  | .error => out.error
  | .port => out.endpoint.port
  | .family => out.endpoint.family
  | .low => out.endpoint.low
  | .high => out.endpoint.high


end Discv5.ShellOpen.RISCV64.Linux
