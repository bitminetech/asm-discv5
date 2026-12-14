import ImportedProofs.Discv5ChallengeNew.RISCV64.HeaderRun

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

variable {store : Discv5.StoreBE.RISCV64.Placement} {plan : Timeline layout ordinary}
  {start : Nat} {code : List instruction} {out : RegisterMachine} {t : CPU}

def secondCode (body : List instruction) := setupCode idNonceBlock 5 ++ body

def SecondTrace (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU)
    (out : RegisterMachine) (code : List instruction) (t : CPU) : Prop :=
  ∃ child body events completed,
    ExecutionAt plan (s.reg 1) start m (setupCode idNonceBlock 5) child ∧
    DrawRun plan (start + (setupCode idNonceBlock 5).length)
      copy linked s initial child (idNonceNext linked current) .idNonce out body events completed ∧
    code = secondCode body ∧ t = restoreRights (idNonceNext linked current) completed

structure SecondRun (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU)
    (out : RegisterMachine) (code : List instruction) (t : CPU) : Prop where
  trace : SecondTrace plan start copy linked s initial m current out code t
  execution : ExecutionAt plan (s.reg 1) start m code out
  length : code.length = 8 + drawCost
  effects : NativeEffects m out
  state : CallerState layout ordinary linked s initial out t
  args : SearchInputs linked s t
  fields : WithIDNonce s t
  saved : SavedFrame s t
  count : t.mem.read64 (cpuRoot s + 144#64) = (cpuInput s).randomCounter + 2#64

theorem second_run (ctx : Context layout ordinary p copy store linked s initial)
    (before : CallerState layout ordinary linked s initial m current)
    (pc : current.pc = resumePC linked Field.nonce.index)
    (cursor : current.reg 10 = cell s 109) (locals : Locals s current)
    (fields : WithNonce s current) (saved : SavedFrame s current)
    (count : current.mem.read64 (cpuRoot s + 144#64) = (cpuInput s).randomCounter + 1#64)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out code t, SecondRun plan start copy linked s initial m current out code t := by
  obtain ⟨child, setup, ready, live, args, write, size, nonce, eff⟩ :=
    idNonce_setup ctx.entry before pc cursor locals plan start
  obtain ⟨out, body, events, completed, draw⟩ := draw_run ctx.entry ctx.copyPlatform ctx.digest
    ctx.copyImage ctx.random ctx.stateAligned ready live (write.saved ctx.entry saved) args
    plan (start + (setupCode idNonceBlock 5).length)
  have sized : WithSize s (idNonceNext linked current) :=
    ⟨fields.lift (write.retain ctx.entry) (by decide), size⟩
  have input := (write.counter ctx.entry).trans count
  refine ⟨_, _, _, ⟨_, _, _, _, setup, draw, rfl, rfl⟩, setup.append draw.execution, ?_,
    eff.trans draw.effects, draw.state, ⟨draw.pc.trans ?_, draw.locals.sp, draw.locals.ctx,
      draw.locals.temp, draw.nonce.trans nonce⟩, ⟨sized.lift draw.retains (by decide), ?_⟩, draw.saved, ?_⟩
  · rw [secondCode, List.length_append, draw.length]
    rfl
  · cases linked <;> rfl
  · rw [← input]
    exact draw.bytes
  · rw [draw.counter, input, BitVec.add_assoc]
    rfl

end Discv5.ChallengeNew.RISCV64
