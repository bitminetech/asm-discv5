import ImportedProofs.Discv5ChallengeNew.RISCV64.DrawRetention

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

open Discv5.Random.RISCV64 (ExactRun WrapperEffect)
variable {draw : Draw}

structure DrawRun (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU) (draw : Draw)
    (out : RegisterMachine) (code : List instruction) (events : List Crypto.RISCV64.Access)
    (completed : CPU) : Prop where
  grant : RandomGrant layout ordinary copy linked (drawChild linked s current) m
  args : DrawArgs linked s current draw
  call :
    let child := drawChild linked s current
    let owns := Discv5.Random.RISCV64.callerBacking layout linked child
    ExactRun (restrictOwnership layout owns) ordinary copy linked child m
      ((ticks plan start drawCost).map (Option.map (restrictPeer (owns := owns)))) events out
  result : WrapperEffect linked (drawChild linked s current) completed
  execution : ExecutionAt plan (s.reg 1) start m code out
  length : code.length = drawCost
  state : CallerState layout ordinary linked s initial out (restoreRights current completed)
  effects : NativeEffects m out
  pc : (restoreRights current completed).pc = resumePC linked draw.index
  locals : Locals s (restoreRights current completed)
  nonce : (restoreRights current completed).reg 18 = current.reg 18
  bytes : BytesAt (restoreRights current completed).mem (cell s draw.offset)
    (drawBytes (cpuInput s).randomKey (current.mem.read64 (cpuRoot s + 144#64)))
  counter : (restoreRights current completed).mem.read64 (cpuRoot s + 144#64) =
    current.mem.read64 (cpuRoot s + 144#64) + 1#64
  saved : SavedFrame s (restoreRights current completed)
  retain : ∀ i < 136, i < draw.offset ∨ draw.offset + 16 ≤ i →
    (restoreRights current completed).mem.read8 (cell s i) = current.mem.read8 (cell s i)

theorem draw_run (entry : Entry layout ordinary p linked s initial)
    (platform : CopyPlatform layout ordinary linked s initial copy)
    (digest : DigestPlatform layout ordinary linked s initial copy) (image : CopyImage linked s)
    (images : DrawImages linked s) (aligned : (cpuRoot s).toNat % 8 = 0)
    (before : CallerState layout ordinary linked s initial m current)
    (locals : Locals s current) (saved : SavedFrame s current)
    (args : DrawArgs linked s current draw) (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out code events completed,
      DrawRun plan start copy linked s initial m current draw out code events completed := by
  have grant := draw_admission entry platform digest image images aligned before args
  have fit : draw.offset + 16 ≤ 136 := Nat.le_trans draw.fit (by decide)
  have cost := (ticks_length plan start drawCost).trans (draw_budget args).symm
  obtain ⟨out, events, completed, path, effect, view, resources, ram, system, effects, segment⟩ :=
    random_stage_scheduled entry before.resources grant args.sp args.state fit args.dst args.width _ cost
  have writes : Footprint m (ticks plan start drawCost) out := by
    intro permitted lease grant
    apply path.native.physical (fun a h => lease a h.1)
    intro peer hit
    obtain ⟨w, member, eq⟩ := List.mem_map.mp hit
    cases w with
    | none => cases eq
    | some w =>
      cases eq
      exact grant _ member
  obtain ⟨code, run, length⟩ := draw_execution entry plan start drawCost writes segment
  obtain ⟨live, nonce⟩ := draw_locals locals effect
  exact ⟨_, _, _, _, grant, args, path, effect, run, length,
    ⟨view, resources, before.system.trans system, before.physical.trans ram⟩, effects,
    effect.ret.trans args.link, live, nonce, draw_result entry before.resources args effect,
    draw_counter args effect, draw_spills entry args saved effect, draw_retain entry args effect⟩

end Discv5.ChallengeNew.RISCV64
