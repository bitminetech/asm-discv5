import Proofs.Discv5ShellOpenARM64LinuxCommute

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Exchange}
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

private theorem public_name {p : Layout} {q : Replies} (left : NameShape p q s)
    (right : NameShape p q u) (pos : s.pc = u.pc) (link : continuation s = continuation u) :
    Discv5.ShellEndpoint.ARM64.SamePublic .linux s u := by
  obtain ⟨a, b, addr, reply, tag, cond⟩ := left
  obtain ⟨a', b', addr', reply', tag', cond'⟩ := right
  rw [reply] at reply'
  cases reply'
  have same (v6 : Discv5.ShellEndpoint.ARM64.familyTag .linux s = 10#16) :=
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
  all_goals simp only [Located] at left right
  all_goals rw [left, right]

private theorem opposite {s u : State} {i j : Slot} {ins : Instr} {base base' : Address}
    (atPC : s.pc = u.pc) (bases : base = base') (user : Fetches base s i ins)
    (normal : ins ≠ .system false 0) (trap : Fetches base' u j (.system false 0)) : False := by
  subst base'
  have idx := pc_unique base (user.2.1.symm.trans (atPC.trans trap.2.1))
  subst j
  exact normal (Option.some.inj (user.2.2.1.symm.trans trap.2.2.1))

private theorem op_unique : ∀ i j : Operation, trapSlot i = trapSlot j → i = j := by
  intro a b
  cases a <;> cases b <;> decide

theorem Guided.public {owner owner' : State} {trace other actual}
    (left : Guided owner c s trace effects t) (right : Guided owner' c u other actual z)
    (same : layout owner = layout owner') (pos : s.pc = u.pc) (eq : effects = actual)
    (returns : t.pc = continuation owner) (returns' : z.pc = continuation owner') :
    trace = other := by
  have bases : owner.pc = owner'.pc := congrArg Layout.pc same
  have stops : continuation owner = continuation owner' := congrArg Layout.stop same
  induction left generalizing u other actual with
  | done =>
    exact (right.replay.returned_only (pos.symm.trans (returns.trans stops))).2.1.symm
  | ordinary i ins fetch live normal loan loc progress step tail ih =>
    cases right with
    | done => exact (live (pos.trans (returns'.trans stops.symm))).elim
    | ordinary j ins' fetch' _ _ _ loc' progress' _ tail' =>
      have ij := pc_unique owner.pc (j := j) (fetch.2.1.symm.trans (pos.trans (by rw [bases]; exact fetch'.2.1)))
      subst j
      have input := Option.some.inj (fetch.2.2.1.symm.trans fetch'.2.2.1)
      subst ins'
      rw [same] at loc progress
      rw [pos] at progress
      rw [loc.same loc' pos i, ih tail' (progress.trans progress'.symm) eq returns]
    | trap _ fetch' => exact (opposite pos bases fetch normal fetch').elim
    | sockaddr pc => exact (slot_not_sockaddr (fetch.2.1.symm.trans (pos.trans (by rwa [bases])))).elim
    | endpoint pc => exact (slot_not_endpoint (fetch.2.1.symm.trans (pos.trans (by rwa [bases])))).elim
  | trap op fetch live loan tail ih =>
    cases right with
    | done => exact (live (pos.trans (returns'.trans stops.symm))).elim
    | ordinary _ _ fetch' _ normal => exact (opposite pos.symm bases.symm fetch' normal fetch).elim
    | trap op' fetch' _ _ tail' =>
      have idx := pc_unique owner.pc (j := trapSlot op') (fetch.2.1.symm.trans (pos.trans (by rw [bases]; exact fetch'.2.1)))
      obtain rfl := op_unique _ _ idx
      obtain ⟨head, rest⟩ := List.cons.inj eq
      have args := congrArg Receipt.call head
      simp only [observed] at args
      rw [pos, args, ih tail' (congrArg (· + 4#64) pos) rest returns]
    | sockaddr pc => exact (slot_not_sockaddr (fetch.2.1.symm.trans (pos.trans (by rwa [bases])))).elim
    | endpoint pc => exact (slot_not_endpoint (fetch.2.1.symm.trans (pos.trans (by rwa [bases])))).elim
  | sockaddr pc live link stack checked source target shape child tail ih =>
    cases right with
    | done => exact (live (pos.trans (returns'.trans stops.symm))).elim
    | ordinary _ _ fetch => exact (slot_not_sockaddr (fetch.2.1.symm.trans (pos.symm.trans (by rwa [← bases])))).elim
    | trap _ fetch => exact (slot_not_sockaddr (fetch.2.1.symm.trans (pos.symm.trans (by rwa [← bases])))).elim
    | endpoint pc' => exact (sockaddr_not_endpoint (pc.symm.trans (pos.trans (by rwa [bases])))).elim
    | sockaddr pc' _ link' _ checked' _ _ shape' child' tail' =>
      rw [same] at shape
      rw [bases] at link
      have lr := link.trans link'.symm
      have pub : Discv5.ShellSockaddr.ARM64.SamePublic _ _ :=
        ⟨pos, shape.1.trans shape'.1.symm, shape.2.1.trans shape'.2.1.symm,
          shape.2.2.1.trans shape'.2.2.1.symm, shape.2.2.2.trans shape'.2.2.2.symm, lr⟩
      have obs := ARM64.Linux.discv5_shell_sockaddr.equal.publicTrace _ _ _ _ _ _ checked checked' pub child child'
      have out := (ARM64.Linux.discv5_shell_sockaddr.equal.abi _ _ _ checked child).2.1
      have out' := (ARM64.Linux.discv5_shell_sockaddr.equal.abi _ _ _ checked' child').2.1
      rw [obs, ih tail' (out.trans (lr.trans out'.symm)) eq returns]
  | endpoint pc live link stack checked source target shape child tail ih =>
    cases right with
    | done => exact (live (pos.trans (returns'.trans stops.symm))).elim
    | ordinary _ _ fetch => exact (slot_not_endpoint (fetch.2.1.symm.trans (pos.symm.trans (by rwa [← bases])))).elim
    | trap _ fetch => exact (slot_not_endpoint (fetch.2.1.symm.trans (pos.symm.trans (by rwa [← bases])))).elim
    | sockaddr pc' => exact (sockaddr_not_endpoint (pc'.symm.trans (pos.symm.trans (by rwa [← bases])))).elim
    | endpoint pc' _ link' _ checked' _ _ shape' child' tail' =>
      rw [same] at shape
      rw [bases] at link
      have lr := link.trans link'.symm
      have pub : Discv5.ShellEndpoint.ARM64.SamePublic .linux _ _ :=
        public_name shape shape' pos lr
      have obs := ARM64.Linux.discv5_shell_endpoint.equal.publicTrace _ _ _ _ _ _ checked checked' pub child child'
      have out := (ARM64.Linux.discv5_shell_endpoint.equal.abi _ _ _ checked child).2.1
      have out' := (ARM64.Linux.discv5_shell_endpoint.equal.abi _ _ _ checked' child').2.1
      rw [obs, ih tail' (out.trans (lr.trans out'.symm)) eq returns]


end Discv5.ShellOpen.ARM64.Linux
