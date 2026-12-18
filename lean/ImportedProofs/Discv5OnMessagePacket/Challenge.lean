import ImportedProofs.Discv5OnMessagePacket.Buffers

namespace Discv5.OnMessagePacket

open ChallengeFind (Slot Result search expired matchesID matchesEndpoint remember)
open SendMessage (Layout SameField field_match Within offset_aligned offset_within)
open SendMessage.Layout (atOffset)
open PacketEncode.Layout (WellLocated)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)

def challengeTable (l : Layout) := atOffset l.stateArea 228784 (32*136)
def challengeSlot (l : Layout) (j : Nat) : Region :=
  ⟨(challengeTable l).base + BitVec.ofNat 64 (j*136),136⟩

def choice (l : Layout) (r : Result) : Word :=
  (r.selected.map fun j => (challengeSlot l j).base).getD 0

variable {l : Layout} {i : Input} {d : SendMessage.Input} {j : Nat}

theorem challenge_table (v : l.Valid d) :
    Within (challengeTable l) l.stateArea ∧ WellLocated (challengeTable l) :=
  ⟨offset_within v.state.1 (by change 228784+32*136 ≤ 245392; decide) (by decide),
   offset_aligned v.state (by change 228784+32*136 ≤ 245392; decide) (by decide) (by decide)⟩

theorem challenge_slot (v : l.Valid d) (limit : j < 32) :
    Within (challengeSlot l j) l.stateArea ∧ WellLocated (challengeSlot l j) ∧
    (challengeSlot l j).base ≠ 0 := by
  obtain ⟨inside,good⟩ := challenge_table v
  have fits : j*136 + 136 ≤ (challengeTable l).bytes := by
    change _ ≤ 32*136
    omega
  have cell : Within (challengeSlot l j) (challengeTable l) := offset_within good.1 fits (by decide)
  refine ⟨cell.trans inside,offset_aligned good fits (by decide) (by omega),?_⟩
  have pos := SendMessage.offset_nat v.state.1 (off := 228784)
    (by decide : 228784 + 32*136 ≤ 245392) (by decide)
  have addr := SendMessage.offset_nat good.1 fits (by decide)
  change (challengeTable l).base.toNat = _ at pos
  change (challengeSlot l j).base.toNat = _ at addr
  intro eq
  rw [eq] at addr
  change 0 = _ at addr
  omega

theorem choice_zero (v : l.Valid d) :
    choice l (probe i) = 0 ↔ (probe i).selected = none := by
  unfold choice
  cases hit : (probe i).selected with
  | none => simp
  | some k =>
    have nz := (challenge_slot v ((probe_valid i).bound _ hit)).2.2
    exact ⟨fun h => False.elim (nz h),by intro h; contradiction⟩

structure SlotAgreement (a b : Slot) : Prop where
  sent : a.sent = b.sent
  sender : SameField a.identifier b.identifier
  endpoint : SameField a.endpoint b.endpoint

theorem scan_agreement {a b : Nat → Slot} {id id' ep ep' : Nat → Byte}
    (table : ∀ k < 32, SlotAgreement (a k) (b k))
    (sender : SameField id id') (address : SameField ep ep') (now flag : Word) :
    ChallengeFind.reference a id ep now flag = ChallengeFind.reference b id' ep' now flag := by
  suffices walk : ∀ n k (spare : Option (Nat × Word)), k+n ≤ 32 →
      search a id ep now flag n k spare = search b id' ep' now flag n k spare from
    walk 32 0 none (by decide)
  intro n
  induction n with
  | zero => intro k spare _; rfl
  | succ n ih =>
    intro k spare bound
    have agree := table k (by omega)
    have stale : expired now (a k) = expired now (b k) := by rw [expired,expired,agree.sent]
    have peer : matchesID id (a k) = matchesID id' (b k) := field_match agree.sender sender
    have udp : matchesEndpoint ep (a k) = matchesEndpoint ep' (b k) :=
      field_match agree.endpoint address
    rw [search,search]
    dsimp only
    rw [stale,peer,udp,agree.sent,ih _ _ (by omega),ih _ _ (by omega)]

def memorySlot (m : Memory) (addr : Word) : Slot :=
  ⟨m.read64 (addr+64),fun k => m.read8 (addr+BitVec.ofNat 64 k),
    fun k => m.read8 (addr+32+BitVec.ofNat 64 k)⟩

structure ChallengeView (l : Layout) (i : Input) (slots : Nat → Slot) (m : Memory) : Prop where
  state : m.read64 (l.scratch.base+8) = l.state
  clock : m.read64 (l.scratch.base+24) = i.now
  sender : SameField (fun k => m.read8 (l.scratch.base+176+BitVec.ofNat 64 k)) (extend i.peer)
  endpoint : SameField (fun k => m.read8 (l.scratch.base+32+BitVec.ofNat 64 k)) (extend i.address)
  table : ∀ k < 32, SlotAgreement (memorySlot m (challengeSlot l k).base) (slots k)

inductive Pass where
  | probe | allocate

def Pass.port : Pass → Port
  | .probe => .probe
  | .allocate => .allocate

def Pass.flag : Pass → Word
  | .probe => 0
  | .allocate => 1

def Pass.slots (i : Input) : Pass → Nat → Slot
  | .probe => i.slots
  | .allocate => afterProbe i

def Pass.result (pass : Pass) (i : Input) : Result :=
  ChallengeFind.reference (pass.slots i) (extend i.peer) (extend i.address) i.now pass.flag

def Pass.sent (pass : Pass) (i : Input) (j : Nat) : Word :=
  if j ∈ (pass.result i).cleared then 0 else (pass.slots i j).sent

theorem first_sent (i : Input) (j : Nat) :
    Pass.probe.sent i j = (afterProbe i j).sent := by
  change (if j ∈ (probe i).cleared then 0 else (i.slots j).sent) = _
  unfold afterProbe
  split <;> rfl

theorem second_sent (miss : (probe i).selected = none) (j : Nat) :
    Pass.allocate.sent i j = (afterProbe i j).sent := by
  change (if j ∈ (allocate i).cleared then 0 else (afterProbe i j).sent) = _
  rw [allocation_preserves miss]
  simp

end Discv5.OnMessagePacket
