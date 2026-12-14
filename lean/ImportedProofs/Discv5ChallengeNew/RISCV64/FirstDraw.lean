import ImportedProofs.Discv5ChallengeNew.RISCV64.PartialSlot
import ImportedProofs.Discv5ChallengeNew.RISCV64.HeaderSetup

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

open Discv5.Random.RISCV64 (entered entry_registers outputRegion wrapperRegion shaAddress)
open Discv5.MessageDecrypt.RISCV64 (childView restoreRights)

structure Context (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (p : Placement) (copy : CopyMap) (store : Discv5.StoreBE.RISCV64.Placement)
    (linked : LinkedImage) (s : CPU) (initial : RegisterMachine) : Prop where
  entry : Entry layout ordinary p linked s initial
  aligned : (s.reg 10).toNat % 8 = 0
  slotAligned : (s.reg 11).toNat % 8 = 0
  stateAligned : (cpuRoot s).toNat % 8 = 0
  copyPlatform : CopyPlatform layout ordinary linked s initial copy
  copyImage : CopyImage linked s
  digest : DigestPlatform layout ordinary linked s initial copy
  random : DrawImages linked s
  find : FindPlatform linked s p initial ordinary
  findImages : FindImages linked s
  storePlatform : StorePlatform layout ordinary linked s initial store
  storeImage : StoreImage linked s

variable {store : Discv5.StoreBE.RISCV64.Placement} {plan : Timeline layout ordinary}
  {start : Nat} {code : List instruction} {out : RegisterMachine} {t : CPU}

def firstCode (front body : List instruction) := front ++ (setupCode clockBlock 2 ++ body)

def FirstTrace (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial out : RegisterMachine) (code : List instruction) (t : CPU) : Prop :=
  ∃ a front b child body events completed,
    IdentityRun plan start copy linked s initial a front b ∧
    ExecutionAt plan (s.reg 1) (start + front.length) a (setupCode clockBlock 2) child ∧
    DrawRun plan (start + front.length + (setupCode clockBlock 2).length)
      copy linked s initial child (clockNext linked b) .iv out body events completed ∧
    code = firstCode front body ∧ t = restoreRights (clockNext linked b) completed

structure FirstRun (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial out : RegisterMachine) (code : List instruction) (t : CPU) : Prop where
  trace : FirstTrace plan start copy linked s initial out code t
  execution : ExecutionAt plan (s.reg 1) start initial code out
  length : code.length = 485 + drawCost
  effects : NativeEffects initial out
  state : CallerState layout ordinary linked s initial out t
  pc : t.pc = resumePC linked Draw.iv.index
  locals : Locals s t
  fields : WithIV s t
  saved : SavedFrame s t
  count : t.mem.read64 (cpuRoot s + 144#64) = (cpuInput s).randomCounter + 1#64

theorem first_run (ctx : Context layout ordinary p copy store linked s initial)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out code t, FirstRun plan start copy linked s initial out code t := by
  obtain ⟨a, front, b, identity⟩ := identity_run ctx.entry ctx.copyPlatform ctx.copyImage ctx.aligned plan start
  obtain ⟨child, setup, before, live, args, write, stamp, effects⟩ := clock_setup ctx.entry ctx.aligned
    ctx.slotAligned identity.state identity.pc identity.locals plan (start + front.length)
  obtain ⟨out, body, events, completed, draw⟩ := draw_run ctx.entry ctx.copyPlatform ctx.digest
    ctx.copyImage ctx.random ctx.stateAligned before live (write.saved ctx.entry identity.saved) args
    plan (start + front.length + (setupCode clockBlock 2).length)
  have stamped : Stamped s (clockNext linked b) :=
    ⟨identity.fields.lift (write.retain ctx.entry) (by decide), stamp⟩
  have input := (write.counter ctx.entry).trans identity.count
  refine ⟨_, _, _, ⟨_, _, _, _, _, _, _, identity, setup, draw, rfl, rfl⟩,
    identity.execution.append (setup.append draw.execution), ?_,
    (identity.effects.trans effects).trans draw.effects, draw.state, draw.pc, draw.locals,
    ⟨stamped.lift draw.retains (by decide), ?_⟩, draw.saved, ?_⟩
  · rw [firstCode, List.length_append, List.length_append, identity.length, draw.length,
      show (setupCode clockBlock 2).length = 7 from rfl, ← Nat.add_assoc]
  · rw [← input]
    exact draw.bytes
  · rw [draw.counter, input]

end Discv5.ChallengeNew.RISCV64
