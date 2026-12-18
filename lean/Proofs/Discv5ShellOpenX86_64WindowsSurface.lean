import Proofs.Discv5ShellOpenX86_64WindowsPrologue
import Proofs.Discv5ShellOpenX86_64WindowsEpilogue

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

open Discv5.Bucket.X86_64 (writeN_outside read_write_word read_word_unchanged offset_in)

inductive Cell
  | fd | life | tag | size | kind | error | port | family | low | high
  deriving DecidableEq

def Cell.offset : Cell → Nat
  | .fd | .size => 0
  | .tag | .kind => 8
  | .life | .error => 16
  | .port => 24
  | .family => 32
  | .low => 40
  | .high => 48

def Cell.inContext : Cell → Bool
  | .fd | .tag | .life => true
  | _ => false

def Cell.region (s : Cpu) (i : Cell) : Region :=
  if i.inContext then context s else eventRegion s

def Cell.addr (s : Cpu) (i : Cell) : Address :=
  (i.region s).base + BitVec.ofNat 64 i.offset

abbrev Surface := Cell → Address

def putCell (v : Surface) (i : Cell) (x : Address) : Surface :=
  fun j => if j = i then x else v j

def inspect (s u : Cpu) : Surface := fun i => u.mem.readSize .q (i.addr s)

def Tail (s t : Cpu) : Prop :=
  ∀ i : Nat, 24 ≤ i → i < 64 →
    t.mem.read (s.regs.rsi + BitVec.ofNat 64 i) = s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

theorem Cell.fits (s : Cpu) (i : Cell) : i.offset + 8 ≤ (i.region s).size := by
  cases i <;> exact of_decide_eq_true rfl

theorem Cell.within (e : Entry g ep s) (i : Cell) {j : Nat} (hj : j < 8) :
    (i.region s).Contains (i.addr s + BitVec.ofNat 64 j) := by
  rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply offset_in (e.regionsValid _ (by unfold region; split <;> simp))
  have := i.fits s
  omega

theorem Cell.localWrite (e : Entry g ep s) (i : Cell) {j : Nat} (hj : j < 8) :
    LocalWrites s (i.addr s + BitVec.ofNat 64 j) := by
  right
  have h := i.within e hj
  unfold Cell.region at h
  split at h
  · exact .inl h
  · exact .inr h

theorem Cell.span (e : Entry g ep s) (i : Cell) : WritesSpan s (i.addr s) 8 := by
  intro j hj
  right
  have h := i.within e hj
  unfold Cell.region at h
  split at h
  · exact .inl h
  · exact .inr h

theorem Cell.separate (e : Entry g ep s) {i k : Cell} (ne : i ≠ k)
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
    · exact e.eventApart _ pi pk
    · exact e.eventApart _ pk pi
    · exact (matchRegion (by simp_all)).elim

theorem tail_outside (e : Entry g ep s) (k : Cell) {i : Nat} (lo : 24 ≤ i) (hi : i < 64)
    {j : Nat} (hj : j < 8) :
    (context s).base + BitVec.ofNat 64 i ≠ k.addr s + BitVec.ofNat 64 j := by
  intro same
  have inside := offset_in
    (e.regionsValid (context s) (by simp)) hi
  rw [same] at inside
  have pk := k.within e hj
  by_cases c : k.inContext
  · have bound : k.offset ≤ 16 := by cases k <;> first | exact of_decide_eq_true rfl | contradiction
    rw [Cell.addr, Cell.region, if_pos c, BitVec.add_assoc, ← BitVec.ofNat_add] at same
    have eq := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp same)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : k.offset + j < 2^64)] at eq
    omega
  · rw [Cell.region, if_neg c] at pk
    exact e.eventApart _ inside pk

theorem storeCells (e : Entry g ep s) (prior : inspect s t = v) (i : Cell) (x : Val)
    (mem : u.mem = t.mem.writeSize .q (i.addr s) x) :
    inspect s u = putCell v i x := by
  funext j
  unfold putCell inspect
  rw [mem]
  split
  · subst j
    exact read_write_word _ _ _
  · rename_i ne
    rw [← prior]
    apply read_word_unchanged
    intro a ha
    exact writeN_outside _ _ _ _ _ (fun _ h => Cell.separate e ne ha h)

theorem Tail.cell (e : Entry g ep s) (tail : Tail s t) (i : Cell) {x : Val}
    (mem : u.mem = t.mem.writeSize .q (i.addr s) x) : Tail s u := by
  intro j lo hi
  rw [mem]
  exact (writeN_outside _ _ _ _ _ (fun _ h => tail_outside e i lo hi h)).trans (tail j lo hi)

def initialized (ep : UDPEndpoint) : Surface
  | .fd => -1
  | .tag => (family ep).toBitVec
  | .size => 56
  | .kind => 6
  | _ => 0

def resultView (ep : UDPEndpoint) (out : Output) : Surface
  | .life => out.context.life.encoding
  | .fd => out.context.slot
  | .tag => (family ep).toBitVec
  | .size => out.size
  | .kind => out.kind
  | .error => out.error
  | .port => out.endpoint.port
  | .family => out.endpoint.family
  | .low => out.endpoint.low
  | .high => out.endpoint.high


end Discv5.ShellOpen.X86_64.Windows
