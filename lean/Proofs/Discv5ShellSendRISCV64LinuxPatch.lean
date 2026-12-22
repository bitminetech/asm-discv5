import Proofs.Discv5ShellSendRISCV64LinuxAuthority
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)
open Discv5.StoreBE.RISCV64 (patchRAM_outside)

set_option maxRecDepth 10000

def Peer (place : Placement) (initial : Machine) (action : Action) (a : Address) : Prop :=
  place.ordinary a ∧ ¬WritableByte place initial a ∧
  ∀ region ∈ immutable initial action, ¬physicalOf place region a

def patch (s : Machine) (a : Address) (b : BitVec 8) : Machine :=
  {s with mem := s.mem.insert a.toNat b}

theorem patchMemory {s : Machine} {p a : Address} {b : BitVec 8} (apart : p ≠ a) :
    (patch s a b).mem[p.toNat]? = s.mem[p.toNat]? :=
  patchRAM_outside _ _ _ _ (fun eq => apart (BitVec.eq_of_toNat_eq eq))

theorem patchKnown {s : Machine} {rf : Registers} (known : agrees s rf) (a : Address) (b : BitVec 8) :
    agrees (patch s a b) rf := by
  intro g
  have read := known g
  cases g <;> exact read

theorem patchRuntime {place : Placement} {initial s : Machine} {a : Address} {b : BitVec 8}
    (stable : RuntimeStable place initial s) (ordinary : place.ordinary a) :
    RuntimeStable place initial (patch s a b) :=
  ⟨stable.1, stable.2.1, stable.2.2.trans (MetadataFrame.insert ordinary b)⟩

theorem patchLoaded {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial s : Machine} {a : Address} {b : BitVec 8}
    (entry : Entry place table socket action initial)
    (same : NonWriteMemory place initial s) (peer : Peer place initial action a) :
    ImageMapped (currentView place (patch s a b)) (pc initial) imageBytes := by
  have loaded := imageStable entry same
  intro i within
  let address := pc initial + BitVec.ofNat 64 i
  have valid := entry.valid (code (pc initial)) (by simp [immutable])
  have codeBound : i < 132 := Nat.lt_trans within (by decide : imageBytes.length < 132)
  have inside := offset_in_region valid codeBound
  have away : place.backing address ≠ a := fun same =>
    peer.2.2 (code (pc initial)) (by simp [immutable]) ⟨address, inside, same⟩
  change (patch s a b).mem[(place.backing address).toNat]?.getD 0 = _
  rw [patchMemory away]
  exact loaded i within

theorem readPeerAway {place : Placement} {initial : Machine}
    {action : Action} {v a : Address}
    (peer : Peer place initial action a) (loan : Readable initial action v) :
    place.backing v ≠ a := by
  intro alias
  obtain ⟨region, member, inside⟩ := loan
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact peer.2.1 ⟨frame initial, by simp [scratch], v, inside, alias⟩
  · exact peer.2.2 (context initial) (by simp [immutable]) ⟨v, inside, alias⟩
  · exact peer.2.2 (actionStorage initial action) (by simp [immutable]) ⟨v, inside, alias⟩

theorem patchWordRead {place : Placement} {action : Action} {initial s : Machine}
    {a address : Address} {b : BitVec 8} (peer : Peer place initial action a)
    (loan : ∀ i < 8, Readable initial action (address + BitVec.ofNat 64 i)) :
    mappedBytes (currentView place (patch s a b)) address 8 =
    mappedBytes (currentView place s) address 8 := by
  apply bytesViewSame
  intro i inside
  exact congrArg (fun b => b.getD 0) (patchMemory (readPeerAway peer (loan i inside)))

private theorem insertIndependently (s : Machine) (p a : Address) (v b : BitVec 8) (apart : p ≠ a) :
    (patch (patch s p v) a b).mem = (patch (patch s a b) p v).mem := by
  unfold patch
  apply Std.ExtHashMap.ext_getElem?
  intro q
  have different : p.toNat ≠ a.toNat := fun h => apart (BitVec.eq_of_toNat_eq h)
  simp only [Std.ExtHashMap.getElem?_insert]
  by_cases left : q = p.toNat
  · subst q
    simp [Ne.symm different]
  · by_cases right : q = a.toNat
    · subst q
      simp [different]
    · simp [Ne.symm left, Ne.symm right]

private theorem writeRAM_peer (s : Machine) (p a : Address) (b : BitVec 8) (w : Nat)
    (data : BitVec (8 * w)) (away : ∀ i < w, p + BitVec.ofNat 64 i ≠ a) :
    (writeRAM (patch s a b) p w data).mem = (patch (writeRAM s p w data) a b).mem := by
  have valid (i : Nat) (present : i ∈ List.range w) := away i (List.mem_range.mp present)
  unfold writeRAM
  change (List.range w).foldl _ (patch s a b).mem = ((List.range w).foldl _ s.mem).insert a.toNat b
  generalize eq : List.range w = indices at valid ⊢
  clear eq away
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons]
    let x := p + BitVec.ofNat 64 i
    let byte := (data >>> (8 * i)).setWidth 8
    have same := insertIndependently s x a byte b (valid i (List.mem_cons_self ..))
    change tail.foldl _ (patch (patch s a b) x byte).mem =
      (tail.foldl _ (patch s x byte).mem).insert a.toNat b
    rw [← same]
    exact ih (patch s x byte) (fun j member => valid j (List.mem_cons_of_mem _ member))

theorem patchPut (s : Machine) (a : Address) (b : BitVec 8) (reg : Register) (v : RegisterType reg) :
    put (patch s a b) reg v = patch (put s reg v) a b := rfl

private theorem patchGPR (s : Machine) (a : Address) (b : BitVec 8) (g : GPR) (v : Address) :
    g.write (patch s a b) v = patch (g.write s v) a b := by
  cases g <;> rfl

private theorem patchLocalMemory {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial s : Machine} {a : Address} {b : BitVec 8} (entry : Entry place table socket action initial)
    (peer : Peer place initial action a) (op : Local) (rf : Registers)
    (store : StoreGranted initial (op.writeAddress rf)) :
    op.memory place rf (patch s a b) = patch (op.memory place rf s) a b := by
  cases op
  all_goals try rfl
  case store64 src dst imm =>
    let address := rf dst + imm.signExtend 64
    have authority := store address rfl
    have backing := entry.granuleContiguous address 8 (.inr (.inr rfl)) authority.1
      (fun i hi => .inr (.inr (authority.2 i hi)))
    have away : ∀ i < 8, place.backing address + BitVec.ofNat 64 i ≠ a := by
      intro i hi same
      obtain ⟨region, member, inside⟩ := authority.2 i hi
      exact peer.2.1 ⟨region, member, _, inside, (backing i hi).trans same⟩
    have memory := writeRAM_peer s (place.backing address) a b 8 (rf src) away
    change writeRAM (patch s a b) (place.backing address) 8 (rf src) =
      patch (writeRAM s (place.backing address) 8 (rf src)) a b
    unfold writeRAM patch at *
    cases s
    simp_all

private theorem patchDestination {place : Placement} {action : Action} {initial s : Machine} {a : Address} {b : BitVec 8}
    (peer : Peer place initial action a) (op : Local) (rf : Registers) (next : Address)
    (loan : LoadGranted initial action (op.readAddress rf)) :
    op.destination (currentView place (patch s a b)) rf next = op.destination (currentView place s) rf next := by
  cases op
  all_goals try rfl
  case load64 dst src imm =>
    have granted := loan (rf src + imm.signExtend 64) rfl
    change some (dst, mappedBytes (currentView place (patch s a b)) (rf src + imm.signExtend 64) 8) =
      some (dst, mappedBytes (currentView place s) (rf src + imm.signExtend 64) 8)
    rw [patchWordRead peer granted.2]

private theorem patchAfter {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial s : Machine} {a : Address} {b : BitVec 8} (entry : Entry place table socket action initial)
    (peer : Peer place initial action a) (slot : Slot) (rf : Registers)
    (loan : LoadGranted initial action ((operation slot).readAddress rf))
    (store : StoreGranted initial ((operation slot).writeAddress rf)) :
    afterNative place (pc initial) slot rf (patch s a b) =
    patch (afterNative place (pc initial) slot rf s) a b := by
  unfold afterNative Local.apply
  rw [patchPut, patchLocalMemory entry peer _ rf store]
  dsimp only
  rw [patchPut, patchDestination peer _ rf _ loan]
  generalize destination : (operation slot).destination (currentView place (put s .nextPC (fallthroughPC (pc initial) slot)))
    rf (fallthroughPC (pc initial) slot) = selected
  cases selected with
  | none => rfl
  | some pair =>
    obtain ⟨g, v⟩ := pair
    change put (g.write (patch _ a b) v) .PC _ = _
    rw [patchGPR]
    rfl

theorem patchNative {place : Placement} {table : DescriptorTable} {socket : Socket}
    {action : Action} {initial s : Machine} {a : Address} {b : BitVec 8}
    (entry : Entry place table socket action initial) (kept : Kept place initial initial s)
    (completion : Completion) (slot : Slot) (ordinary : slot ≠ 33)
    (scalar : ordinaryInstruction (operation slot).lower = true) (rf : Registers) (known : agrees s rf)
    (atPC : s.regs.get? .PC = some (sitePC (pc initial) slot))
    (loan : LoadGranted initial action ((operation slot).readAddress rf))
    (store : StoreGranted initial ((operation slot).writeAddress rf))
    (aligned : Sail.BitVec.access (nextPC (pc initial) slot rf) 0 = 0#1)
    (peer : Peer place initial action a) :
    Replay place completion (pc initial) (link initial) (patch s a b)
      [observe (pc initial) (siteAt slot) s] [] (patch (afterNative place (pc initial) slot rf s) a b) := by
  have patched := patchKnown known a b
  have step := nativeStepLoaded entry (patchRuntime (kept.runtime entry) peer.1)
    (patchLoaded entry kept.memory peer) completion slot ordinary scalar rf patched atPC loan store aligned
  have observed : observe (pc initial) (siteAt slot) (patch s a b) = observe (pc initial) (siteAt slot) s := by
    unfold observe
    rw [if_neg (nativeOffset ordinary), if_neg (nativeOffset ordinary), ← operationPinned,
      nativeData _ _ patched, nativeData _ _ known]
  have actual := step.replay
  rw [patchAfter entry peer slot rf loan store, observed] at actual
  exact actual

inductive Mirrored (place : Placement) (completion : Completion) (initial : Machine) (action : Action) :
    Machine → List Observation → List Effect → Machine → Prop where
  | done (s : Machine) : Mirrored place completion initial action s [] [] s
  | next {s t final : Machine} {later : List Observation} {emitted remaining : List Effect} {observation : Observation}
      (head : Replay place completion (pc initial) (link initial) s [observation] emitted t)
      (patchHead : ∀ a b, Peer place initial action a →
        Replay place completion (pc initial) (link initial) (patch s a b) [observation] emitted (patch t a b))
      (tail : Mirrored place completion initial action t later remaining final) :
      Mirrored place completion initial action s (observation :: later) (emitted ++ remaining) final

end Discv5.ShellSend.RISCV64.Linux
