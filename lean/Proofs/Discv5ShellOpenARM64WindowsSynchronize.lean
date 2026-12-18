import Proofs.Discv5ShellOpenARM64WindowsCommute

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

private theorem split_word {n : Nat} {x y : BitVec n} {a b : BitVec 8}
    (same : x ++ a = y ++ b) : x = y ∧ a = b := by
  constructor
  · simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' 8 n) same
  · simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 8) same

private theorem halfwords {m n : Memory} {x y : Address} (same : m.read64 x = n.read64 y) :
    m.read16 x = n.read16 y ∧ m.read16 (x + 2#64) = n.read16 (y + 2#64) := by
  simp only [Memory.read64] at same
  obtain ⟨same, b0⟩ := split_word same
  obtain ⟨same, b1⟩ := split_word same
  obtain ⟨same, b2⟩ := split_word same
  obtain ⟨_, b3⟩ := split_word same
  constructor
  · simp only [Memory.read16, b0, b1]
  · simp only [Memory.read16, BitVec.add_assoc]
    change m.read8 (x + 3#64) ++ m.read8 (x + 2#64) = n.read8 (y + 3#64) ++ n.read8 (y + 2#64)
    rw [b2, b3]

theorem public_name {p : Layout} {q : Replies} (left : NameShape p q s)
    (right : NameShape p q u) (pos : s.pc = u.pc) (link : continuation s = continuation u) :
    Discv5.ShellEndpoint.ARM64.SamePublic .windows s u := by
  obtain ⟨a, b, addr, reply, tag, cond⟩ := left
  obtain ⟨a', b', addr', reply', tag', cond'⟩ := right
  rw [reply] at reply'
  cases reply'
  have same (v6 : Discv5.ShellEndpoint.ARM64.familyTag .windows s = 10#16) :=
    And.intro ((cond (tag.symm.trans v6)).1.trans (cond' (tag.symm.trans v6)).1.symm)
      (halfwords ((cond (tag.symm.trans v6)).2.trans (cond' (tag.symm.trans v6)).2.symm))
  refine ⟨pos, a.trans a'.symm, b.trans b'.symm, link, tag.trans tag'.symm, ?_, ?_⟩
  · intro v6
    unfold Discv5.ShellEndpoint.ARM64.lowPrefix Discv5.ShellEndpoint.ARM64.input
    rw [(same v6).1, (same v6).2.1]
  · intro v6 _
    have eq := (same v6).2.2
    rw [BitVec.add_assoc, BitVec.add_assoc] at eq
    exact congrArg (· == 65535#16) eq

theorem Located.same {p : Layout} {ins : Instr} (left : Located p s ins) (right : Located p u ins)
    (pos : s.pc = u.pc) (idx : Slot) : observe idx ins s = observe idx ins u := by
  cases ins <;> simp only [observe, Discv5.ShellSockaddr.ARM64.observe, pos]
  all_goals try simp only [Located] at left right
  all_goals try rw [left, right]
  all_goals
    rename_i mode
    cases mode <;> rename_i reg offset <;> cases reg
    all_goals first | rw [left, right] | (change s.sp + offset = _ at left; change u.sp + offset = _ at right; simp [evalAddrMode, State.readReg64, left, right])

def AlignedLink (owner s u : State) : Prop :=
  continuation s = continuation u ∨ s.pc = continuation owner ∨ ∃ i, s.pc = pcAt owner.pc i

private def inside (a : Address) : Bool :=
  a == BitVec.ofNat 64 (((a.toNat / 4) % 114) * 4)

private def localNext (i : Slot) (taken : Bool) : Instr → Bool
  | .bl _ | .ret _ => true
  | .b delta => inside (BitVec.ofNat 64 (i.val * 4) + delta)
  | .bCond _ delta | .cbz _ _ _ delta =>
    inside (BitVec.ofNat 64 (i.val * 4) + (if taken then delta else 4))
  | _ => inside (BitVec.ofNat 64 (i.val * 4) + 4)

private theorem all_local : ∀ i : Slot, ∀ taken : Bool,
    ((decoded i).map (localNext i taken)).getD false = true := by decide +kernel

private theorem inside_slot {a : Address} (base : Address) (ok : inside a = true) :
    ∃ j, base + a = pcAt base j := by
  refine ⟨⟨(a.toNat / 4) % 114, Nat.mod_lt _ (by decide)⟩, ?_⟩
  exact congrArg (base + ·) (eq_of_beq ok)

theorem after_instruction {owner owner' : State} {ins : Instr} (fetch : Fetches owner.pc s i ins)
    (same : s.pc = u.pc) (progress : t.pc = targetPC (layout owner) c.replies i s.pc ins)
    (step : (userProgram owner.pc).evalInst ins s = t)
    (step' : (userProgram owner'.pc).evalInst ins u = z) : AlignedLink owner t z := by
  have ok := all_local i (branchTaken (layout owner) c.replies i)
  rw [fetch.2.2.1] at ok
  rw [fetch.2.1] at progress
  cases ins <;> simp only [targetPC, pcAt, BitVec.add_assoc] at progress
  all_goals try exact Or.inr (Or.inr (progress ▸ inside_slot owner.pc ok))
  all_goals try exact Or.inr (Or.inl progress)
  all_goals try
    left
    rw [← step, ← step']
    change s.pc + 4#64 = u.pc + 4#64
    rw [same]

theorem stub_link (base : Address) (op : Operation) (i : Fin 3) (s : State) :
    continuation ((userProgram base).evalInst (stubInstruction op i) s) = continuation s := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases index with rfl | rfl | rfl
  · rfl
  · change continuation ((userProgram base).evalInst
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) (iatOffset op))) s) = _
    simp only [Program.evalInst, execInstWithSvc, execLdr]
    repeat' first | rfl | split
  · rfl

theorem stub_public {op : Operation} {i : Fin 3} {base : Address} (pos : s.pc = u.pc)
    (left : i.val = 1 → s.readReg64 (.gpr 16) + iatOffset op = iatSlot op base)
    (right : i.val = 1 → u.readReg64 (.gpr 16) + iatOffset op = iatSlot op base) :
    stubObserve op i s = stubObserve op i u := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases index with rfl | rfl | rfl
  · change Observation.user ⟨s.pc, none, none⟩ = Observation.user ⟨u.pc, none, none⟩
    rw [pos]
  · change Observation.user ⟨s.pc, some (s.readReg64 (.gpr 16) + iatOffset op, 8), none⟩ =
      Observation.user ⟨u.pc, some (u.readReg64 (.gpr 16) + iatOffset op, 8), none⟩
    rw [pos, left rfl, right rfl]
  · change Observation.user ⟨s.pc, none, none⟩ = Observation.user ⟨u.pc, none, none⟩
    rw [pos]

end Discv5.ShellOpen.ARM64.Windows
