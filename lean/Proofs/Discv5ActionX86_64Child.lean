import Proofs.Discv5ActionX86_64Reserve
import Proofs.Discv5ZeroX86_64

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less read_write_word offset_in)

set_option maxRecDepth 9500
set_option maxHeartbeats 3000000

theorem child_link (s : Cpu) : Discv5.Zero.X86_64.continuation (entered s) = resume s.rip :=
  read_write_word _ _ _

theorem child_returns_stack (s : Cpu) : (entered s).regs.rsp + 8#64 = spillAddress s 7 := by
  change spillAddress s 8 + 8#64 = spillAddress s 7
  rw [← spill_one_less]
  exact BitVec.sub_add_cancel _ _

theorem spill_nat {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) {n : Nat} (bound : n ≤ 8) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have enough := entry.stackLower
  have word : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [word]; omega), word]

theorem child_output {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (space : size s ≤ available s) :
    ∀ a, (Discv5.Zero.X86_64.outputExtent (entered s)).Contains a → (loan s).Contains a :=
  region_subset (output_span entry space)

theorem child_slot {g : Grants} {extent : Nat} {s : Cpu} (_entry : Entry g extent s) :
    ∀ a, (Discv5.Zero.X86_64.returnSlot (entered s)).Contains a → (stack s).Contains a := by
  intro a hit
  change (spillAddress s 8).toNat ≤ a.toNat ∧ a.toNat < (spillAddress s 8).toNat + 8 at hit
  change (spillAddress s 8).toNat ≤ a.toNat ∧ a.toNat < (spillAddress s 8).toNat + 64
  omega

theorem child_loaded {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    Discv5.Zero.X86_64.ImageLoaded (entered s).rip (entered s).mem := by
  have loaded := entry.childImage
  change Discv5.Zero.X86_64.memoryImage (target s.rip) s.mem = Discv5.Zero.X86_64.image at loaded
  change Discv5.Zero.X86_64.memoryImage (target s.rip) (entered s).mem = Discv5.Zero.X86_64.image
  rw [← loaded]
  unfold Discv5.Zero.X86_64.memoryImage
  apply List.map_congr_left
  intro i member
  have hit : (childCode s).Contains (target s.rip + BitVec.ofNat 64 i) :=
    offset_in entry.childValid (List.mem_range.mp member)
  rw [entered_frame entry _ (fun a => (entry.stackApart _ a).2.1 hit) (fun a => (entry.bufferApart _ a).2.1 hit)]

theorem resume_inside {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    (callerCode s).Contains (resume s.rip) := offset_in entry.callerValid (i := 74) (by change 74 < 100; decide)

theorem zero_entry {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (space : size s ≤ available s) :
    Discv5.Zero.X86_64.Entry g (entered s) := by
  have low := entry.stackLower
  have alignment := entry.stackAligned
  have upper := s.regs.rsp.isLt
  have rsp : ((entered s).regs.rsp).toNat = s.regs.rsp.toNat - 64 := spill_nat entry (n := 8) (by decide)
  have childCodeDef : Discv5.Zero.X86_64.codeExtent (entered s) = childCode s := rfl
  have ready : (entered s).flags.df = false := by
    change s.flags.df = false
    exact entry.forward
  refine ⟨child_loaded entry, entry.running, ready, entry.childValid, output_valid entry space,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (entered s).regs.rsp.toNat + 8 ≤ 2^64
    rw [rsp]
    omega
  · intro a code buf
    exact (entry.bufferApart a (child_output entry space a buf)).2.1 code
  · intro a stk buf
    exact (entry.stackApart a (child_slot entry a stk)).2.2.2.1 (child_output entry space a buf)
  · rw [rsp]
    omega
  · rw [child_link]
    exact (entry.codeGrant _ (.inl (resume_inside entry))).2
  · rw [child_link]
    exact (entry.codeGrant _ (.inl (resume_inside entry))).1
  · rw [childCodeDef, child_link]
    exact entry.codeApart _ (resume_inside entry)
  · intro a hit
    exact entry.codeGrant a (.inr hit)
  · intro a hit
    have granted := entry.actionGrant a (child_output entry space a hit)
    exact ⟨granted.2.1, granted.2.2⟩
  · intro a hit
    have granted := entry.writeStack a (child_slot entry a hit)
    exact ⟨granted.1, granted.2.2⟩

def zeroedState (s : Cpu) : Cpu := Discv5.Zero.X86_64.afterCall (entered s)

def zeroTrace (s : Cpu) : List Discv5.Zero.X86_64.Observation :=
  Discv5.Zero.X86_64.callTrace (target s.rip) (output s) (spillAddress s 8) (size s)

theorem zero_replay_from_boundary {g : Grants} {u : Cpu} (boundary : Discv5.Zero.X86_64.Entry g u) :
    Discv5.Zero.X86_64.Completed u (Discv5.Zero.X86_64.afterCall u)
      (Discv5.Zero.X86_64.callTrace u.rip u.regs.rdi u.regs.rsp u.regs.rsi.toNat) := by
  have span (j : Nat) (member : j ∈ Discv5.Zero.X86_64.offsets) : j < Discv5.Zero.X86_64.image.length := by
    simp only [Discv5.Zero.X86_64.offsets, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with (rfl | rfl | rfl | rfl | rfl) <;> decide
  have stop (j : Nat) (member : j ∈ Discv5.Zero.X86_64.offsets) :
      Discv5.Zero.X86_64.continuation u ≠ u.rip + BitVec.ofNat 64 j := by
    intro equal
    apply boundary.outside
    rw [equal]
    exact offset_in boundary.codeValid (span j member)
  have code (i : Nat) (hi : i < u.regs.rsi.toNat) (j : Nat) (hj : j < Discv5.Zero.X86_64.image.length) :
      u.rip + BitVec.ofNat 64 j ≠ u.regs.rdi + BitVec.ofNat 64 i := by
    intro eq
    have insideOutput := offset_in boundary.outputValid hi
    exact boundary.separateCode _ (offset_in boundary.codeValid hj) (eq.symm ▸ insideOutput)
  have keep (i : Nat) (hi : i < u.regs.rsi.toNat) (j : Nat) (hj : j < 8) :
      u.regs.rsp + BitVec.ofNat 64 j ≠ u.regs.rdi + BitVec.ofNat 64 i := by
    intro eq
    have insideOutput := offset_in boundary.outputValid hi
    exact boundary.separateReturn _ (offset_in boundary.returnSlotValid hj) (eq.symm ▸ insideOutput)
  exact ⟨Discv5.Zero.X86_64.replay u boundary.live boundary.forward boundary.loaded boundary.linkCanonical
    stop code keep, rfl⟩

theorem zero_run {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (space : size s ≤ available s) :
    Discv5.Zero.X86_64.Completed (entered s) (zeroedState s) (zeroTrace s) :=
  zero_replay_from_boundary (zero_entry entry space)

theorem zero_stable (callee : Equal Discv5.Zero.X86_64.requirements)
    {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) (space : size s ≤ available s) :
    AuthorityFrame s (zeroedState s).mem := by
  have proof := callee.memorySafety g _ _ _ (zero_entry entry space) (zero_run entry space)
  intro a outStack outBuffer
  rw [proof.2 a (fun hit => outBuffer (child_output entry space a hit))]
  exact entered_frame entry a outStack outBuffer

end Discv5.Action.X86_64
