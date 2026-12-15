import Proofs.Discv5ShellReceiveMacOSX86ABI
import Proofs.Discv5ShellReceiveMacOSX86CopyoutFrame
import Proofs.Discv5ShellReceiveX86_64LinuxPrologue

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.Bucket.X86_64 (spill_one_less spills push_effect read_word_unchanged read_write_word)
open Discv5.ShellReceive.X86_64.Linux (afterPush pushInstruction)
open Discv5.ShellReceive.MacOS.Imports (intelImages)

def SpillApart (s : Cpu) (a : Val) := ∀ n < 6, WordApart (spillAddress s (n+1)) a

theorem spills_frame {s : Cpu} {a : Val} (outside : SpillApart s a) (n : Nat) (fit : n ≤ 6) :
    (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => rfl
  | succ n ih => exact ((outside n fit).read _ _).trans (ih (by omega))

theorem disjoint_slots (s : Cpu) (i j : Nat) (before : i < j) (fit : j ≤ 6)
    (k : Nat) (hk : k < 8) :
    WordApart (spillAddress s j) (spillAddress s i + BitVec.ofNat 64 k) := by
  intro l hl h
  unfold spillAddress at h
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_right_inj] at h
  have same := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat] at same
  omega

theorem earlier_slot (s : Cpu) (n i : Nat) (fit : n < 6) (before : i ≤ n) :
    (spills s (n+1)).readSize .q (spillAddress s i) =
      (spills s n).readSize .q (spillAddress s i) :=
  read_word_unchanged _ fun k hk =>
    (disjoint_slots s i (n+1) (by omega) (by omega) k hk).read _ _

theorem spills_saved (s : Cpu) (n : Nat) (fit : n ≤ 6) :
    (spills s n).readSize .q (spillAddress s 0) = continuation s ∧
    ∀ i < n, (spills s n).readSize .q (spillAddress s (i + 1)) =
      s.regs.get (spillRegister i) := by
  induction n with
  | zero =>
    refine ⟨?_, fun _ h => by omega⟩
    simp [spillAddress, spills, continuation]
  | succ n ih =>
    obtain ⟨ret, saved⟩ := ih (by omega)
    refine ⟨(earlier_slot s n 0 fit (by omega)).trans ret, ?_⟩
    intro i hi
    by_cases last : i = n
    · subst i; exact read_write_word _ _ _
    exact (earlier_slot s n (i+1) fit (by omega)).trans (saved i (by omega))

structure InitialImage (s : Cpu) (exports : String → Val) : Prop where
  endpoint : EndpointImage s s.mem
  protectedEndpoint : EndpointProtected s (SpillApart s)
  body : loaded s.mem s.rip linkedBody
  imports : ResolvedImports s.rip exports s.mem
  code : ∀ i < linkedBody.length, SpillApart s (s.rip + BitVec.ofNat 64 i)
  stubs : ∀ i ∈ intelImages, ∀ n < i.trampolineCode.length,
    SpillApart s (rebaseAddress s.rip i.trampoline + BitVec.ofNat 64 n)
  slots : ∀ i ∈ intelImages, ∀ n < 8, SpillApart s (rebaseAddress s.rip i.pointerSlot + BitVec.ofNat 64 n)

theorem InitialImage.after {s : Cpu} {exports : String → Val} (h : InitialImage s exports)
    (n : Nat) (fit : n ≤ 6) : loaded (spills s n) s.rip linkedBody :=
  fun i hi => (spills_frame (h.code i hi) n fit).trans (h.body i hi)

theorem InitialImage.stable {s : Cpu} {exports : String → Val} (h : InitialImage s exports) :
    Stable s exports (spills s 6) := by
  obtain ⟨link, regs⟩ := spills_saved s 6 (by decide)
  rw [show spillAddress s 0 = s.regs.rsp by simp [spillAddress]] at link
  exact ⟨h.after 6 (by decide), ⟨link, regs⟩,
    imports_preserved h.imports
      (fun i hi n hn => spills_frame (h.stubs i hi n hn) 6 (by decide))
      (fun i hi n hn => spills_frame (h.slots i hi n hn) 6 (by decide)),
    h.endpoint.preserved fun i hi => spills_frame (h.protectedEndpoint i hi) 6 (by decide)⟩

end Discv5.ShellReceive.MacOS.X86_64
