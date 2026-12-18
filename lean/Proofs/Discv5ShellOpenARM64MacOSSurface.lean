import Proofs.Discv5ShellOpenARM64MacOSSaved
import Proofs.Discv5ShellOpenMacOS
import Proofs.Discv5ShellSockaddrARM64Step

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)
open Discv5.ENREndpoint.ARM64 (read64_same)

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

def Cell.region (s : State) (i : Cell) : Region :=
  if i.inContext then context s else eventStorage s

def Cell.addr (s : State) (i : Cell) : Address :=
  (i.region s).base + BitVec.ofNat 64 i.offset

abbrev Surface := Cell → Address

def put (v : Surface) (i : Cell) (x : Address) : Surface :=
  fun j => if j = i then x else v j

def inspect (s t : State) : Surface := fun i => t.mem.read64 (i.addr s)

structure Working (s t : State) (v : Surface) : Prop where
  frame : Frame s t
  saved : Saved s t
  running : t.status = .Running
  stack : t.sp = localBase s
  inputAddr : t.readReg64 (.gpr 19) = (input s).base
  contextAddr : t.readReg64 (.gpr 20) = (context s).base
  eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base
  surface : inspect s t = v
  tail : ∀ i : Nat, 16 ≤ i → i < 64 →
    t.mem.cells ((context s).base + BitVec.ofNat 64 i) =
    s.mem.cells ((context s).base + BitVec.ofNat 64 i)

variable {ep : UDPEndpoint} {s t u : State} {v : Surface}

omit host in
theorem Cell.caller (s : State) (i : Cell) : i.region s ∈ callerWrites s := by
  unfold region
  split <;> simp [callerWrites]

theorem Cell.writable (s : State) (i : Cell) : i.region s ∈ writableRegions s := by
  unfold region
  split <;> simp [writableRegions, callerWrites]

omit host in
theorem Cell.fits (s : State) (i : Cell) : i.offset + 8 ≤ (i.region s).size := by
  cases i <;> exact of_decide_eq_true rfl

theorem Cell.within (e : Entry ep s) (i : Cell) {j : Nat} (hj : j < 8) :
    (i.region s).Contains (i.addr s + BitVec.ofNat 64 j) :=
  offset_span (e.regions (i.region s) (by simp [i.writable])) (i.fits s) j hj

theorem Cell.off_stack (e : Entry ep s) (i : Cell) (a : Address)
    (inside : (frame s).Contains a) : ¬ (i.region s).Contains a := by
  unfold region
  split
  · exact e.stackApart a inside
  · exact e.outputApart a inside

theorem Cell.separate (e : Entry ep s) {i k : Cell} (ne : i ≠ k)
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
    · exact e.outputsApart _ pi pk
    · exact e.outputsApart _ pk pi
    · exact (matchRegion (by simp_all)).elim

theorem tail_outside (e : Entry ep s) (k : Cell) {i : Nat} (lo : 16 ≤ i) (hi : i < 64)
    {j : Nat} (hj : j < 8) :
    (context s).base + BitVec.ofNat 64 i ≠ k.addr s + BitVec.ofNat 64 j := by
  intro same
  have inside := Discv5.Bucket.ARM64.offset_in
    (e.regions (context s) (by simp [writableRegions, callerWrites])) hi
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
    exact e.outputsApart _ inside pk

theorem Working.putCell (e : Entry ep s) (w : Working s t v) (i : Cell) (value : Address) :
    Working s (t.setMem (t.mem.write64 (i.addr s) value)) (put v i value) := by
  refine ⟨frame_write w.frame _ _ (fun j hj => ⟨_, i.writable s, i.within e hj⟩),
    saved_after w.saved ?_, w.running, w.stack, w.inputAddr, w.contextAddr, w.eventAddr, ?_, ?_⟩
  · intro j hj
    apply write64_outside
    rintro ⟨k, hk, eq⟩
    have inside := i.within e hk
    rw [← eq] at inside
    exact i.off_stack e _ (saved_in_frame e j hj) inside
  · funext k
    change (t.mem.write64 (i.addr s) value).read64 (k.addr s) = _
    unfold put
    split
    · rename_i eq
      subst k
      exact read64_write64 _ _ _
    · rename_i ne
      rw [read64_write64_disjoint _ _ _ _ (fun j hj ⟨l, hl, eq⟩ => Cell.separate e ne hj hl eq)]
      exact congrFun w.surface k
  · intro j lo hi
    rw [← w.tail j lo hi]
    exact write64_outside _ _ _ _ (fun ⟨k, hk, eq⟩ => tail_outside e i lo hi hk eq)

theorem Working.same (w : Working s t v) (mem : u.mem = t.mem) (running : u.status = .Running)
    (stack : u.sp = t.sp) (x19 : u.readReg64 (.gpr 19) = t.readReg64 (.gpr 19))
    (x20 : u.readReg64 (.gpr 20) = t.readReg64 (.gpr 20))
    (x21 : u.readReg64 (.gpr 21) = t.readReg64 (.gpr 21)) : Working s u v :=
  ⟨frame_same_memory mem.symm w.frame, saved_same_memory mem.symm w.saved, running,
    stack.trans w.stack, x19.trans w.inputAddr, x20.trans w.contextAddr, x21.trans w.eventAddr,
    by rw [← w.surface]; unfold inspect; rw [mem], by rw [mem]; exact w.tail⟩

theorem parked_working (e : Entry ep s) : Working s (parkedEvent s) (inspect s (parkedEvent s)) := by
  have size : (Discv5.Bucket.ARM64.savedBytes s 4).length ≤ 208 := by
    rw [Discv5.Bucket.ARM64.saved_length]
    decide
  refine ⟨pushed_frame e size rfl, saved_parked s, e.running, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i _ hi
  apply Discv5.Copy.ARM64.writeBytes_outside
  rintro ⟨k, hk, eq⟩
  rw [Discv5.Bucket.ARM64.saved_length] at hk
  have inside := Discv5.Bucket.ARM64.offset_in
    (e.regions (context s) (by simp [writableRegions, callerWrites])) hi
  rw [eq] at inside
  exact e.stackApart _ (saved_in_frame e k hk) inside

end Discv5.ShellOpen.ARM64.MacOS
