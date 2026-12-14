import ImportedProofs.Discv5ChallengeNew.RISCV64.SlotBounds

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Reseed.RISCV64 (read64_of_bytes)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

structure IdentityFields (s t : CPU) : Prop where
  sender : ∀ i : Fin 32, t.mem.read8 (cell s i.val) = (cpuInput s).sender i
  endpoint : ∀ i : Fin 32, t.mem.read8 (cell s (32 + i.val)) = (cpuInput s).endpoint i
  padding : t.mem.read8 (cell s 135) = s.mem.read8 (cell s 135)

theorem identity_fields {a b c t : CPU} (entry : Entry layout ordinary p linked s initial)
    (first : a.mem = savedMemory s) (sender : FieldResult linked s a b .sender)
    (same : c.mem = b.mem) (endpoint : FieldResult linked s c t .endpoint) :
    IdentityFields s t ∧ SavedFrame s t ∧ t.mem.read64 (cpuRoot s + 144#64) = (cpuInput s).randomCounter := by
  have senderSaved := sender.spills entry (by intro x _; rw [first])
  refine ⟨⟨?_, ?_, ?_⟩, endpoint.spills entry (by intro x h; rw [same]; exact senderSaved x h), ?_⟩
  · intro i
    rw [endpoint.untouched entry.slotFits (i := i.val) (by omega) (.inl i.isLt), same]
    have value := sender.bytes i.val i.isLt
    rw [show Field.sender.offset = 0 from rfl, Nat.zero_add] at value
    exact value
  · intro i
    exact endpoint.bytes i.val i.isLt
  · rw [endpoint.untouched entry.slotFits (by decide) (.inr (by decide)), same,
      sender.untouched entry.slotFits (by decide) (.inr (by decide)), first]
    exact spill_outside entry (fun h => (tail_frames entry).1 _ h (cell_in entry.slotFits (by decide)))
  · rw [endpoint.counter_kept entry, same, sender.counter_kept entry, first]
    apply read64_of_bytes
    intro i
    exact spill_outside entry (fun h => (tail_frames entry).2.1 _ h
      (region_contains_offset _ entry.counterFits i.val i.isLt))

def identityCode (first second : List instruction) :=
  setupCode prologueBlock 0 ++ (first ++ (setupCode endpointBlock 1 ++ second))

def IdentityTrace (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial out : RegisterMachine) (code : List instruction) (t : CPU) : Prop :=
  ∃ a last b first c serial second,
    let pos := start + (setupCode prologueBlock 0).length
    let entered := enterEndpoint linked (copyResult layout (enterSender linked s) last)
    ExecutionAt plan (s.reg 1) start initial (setupCode prologueBlock 0) a ∧
    CopyRun plan pos copy linked s initial a (enterSender linked s) .sender last b first ∧
    ExecutionAt plan (s.reg 1) (pos + first.length) b (setupCode endpointBlock 1) c ∧
    CopyRun plan (pos + first.length + (setupCode endpointBlock 1).length)
      copy linked s initial c entered .endpoint serial out second ∧
    code = identityCode first second ∧ t = copyResult layout entered serial

structure IdentityRun (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial out : RegisterMachine) (code : List instruction) (t : CPU) : Prop where
  trace : IdentityTrace plan start copy linked s initial out code t
  execution : ExecutionAt plan (s.reg 1) start initial code out
  length : code.length = 478
  effects : NativeEffects initial out
  state : CallerState layout ordinary linked s initial out t
  pc : t.pc = wrappedAddress linked + 70#64
  locals : Locals s t
  fields : IdentityFields s t
  saved : SavedFrame s t
  count : t.mem.read64 (cpuRoot s + 144#64) = (cpuInput s).randomCounter

theorem identity_run (entry : Entry layout ordinary p linked s initial)
    (platform : CopyPlatform layout ordinary linked s initial copy) (image : CopyImage linked s)
    (aligned : (s.reg 10).toNat % 8 = 0) (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out code t, IdentityRun plan start copy linked s initial out code t := by
  obtain ⟨a, save, state, locals, args, first, eff⟩ := sender_setup entry aligned plan start
  let pos := start + (setupCode prologueBlock 0).length
  obtain ⟨last, b, left, sender⟩ := copy_run entry platform image state locals args plan pos
  obtain ⟨c, mid, next, live, actual, kept, eff'⟩ :=
    endpoint_setup entry sender.state sender.post.pc sender.post.locals plan (pos + left.length)
  obtain ⟨serial, out, right, endpoint⟩ := copy_run entry platform image next live actual plan
    (pos + left.length + (setupCode endpointBlock 1).length)
  obtain ⟨fields, saved, count⟩ := identity_fields entry first sender.post kept endpoint.post
  refine ⟨_, _, _, ⟨_, _, _, _, _, _, _, save, sender, mid, endpoint, rfl, rfl⟩,
    save.append (sender.execution.append (mid.append endpoint.execution)), ?_,
    ((eff.trans sender.effects).trans eff').trans endpoint.effects, endpoint.state,
    endpoint.post.pc.trans ?_, endpoint.post.locals, fields, saved, count⟩
  · simp only [identityCode, List.length_append, sender.length, endpoint.length]
    rfl
  · cases linked <;> rfl

end Discv5.ChallengeNew.RISCV64
