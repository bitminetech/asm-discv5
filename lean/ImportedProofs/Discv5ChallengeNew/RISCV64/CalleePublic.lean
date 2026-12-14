import ImportedProofs.Discv5ChallengeNew.RISCV64.SearchPublic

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

variable {plan' : Timeline layout ordinary} {initial' m' out' : RegisterMachine}
  {start' : Nat} {current' : CPU} {code' : List instruction}

theorem SamePublic.copy_trace (same : SamePublic s t) (linked : LinkedImage) (field : Field) :
    field.events linked s = field.events linked t := by
  cases field <;> simp only [Field.events, Field.target, Field.source, endpointLoan, senderLoan, nonceLoan,
    same.dest, same.scratch]

theorem DrawRun.public {draw : Draw} {events events' completed completed'}
    (same : SamePublic s t)
    (left : DrawRun plan start copy linked s initial m current draw out code events completed)
    (right : DrawRun plan' start' copy linked t initial' m' current' draw out' code' events' completed') :
    events = events' := by
  have inputs : Discv5.Random.RISCV64.SamePublic current current' :=
    ⟨left.args.sp.trans (same.frame.trans right.args.sp.symm),
      left.args.state.trans (same.state.trans right.args.state.symm),
      left.args.dst.trans ((same.cell_eq draw.offset).trans right.args.dst.symm),
      left.args.width.trans right.args.width.symm, left.args.link.trans right.args.link.symm⟩
  exact _root_.RISCV64.discv5_random.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (show Discv5.Random.RISCV64.SamePublic (drawChild linked s current) (drawChild linked t current') from
      ⟨inputs.stack, inputs.state, inputs.cursor, inputs.length, inputs.continuation⟩)
    left.call.native right.call.native

theorem StoreRun.public {events events' last last'}
    (same : SamePublic s t)
    (a : SequenceArgs linked s current (s.reg 11 + 127#64))
    (b : SequenceArgs linked t current' (t.reg 11 + 127#64))
    (first : VirtualState layout m current) (second : VirtualState layout m' current')
    (left : StoreRun plan start store linked s initial m current last out events code)
    (right : StoreRun plan' start' store linked t initial' m' current' last' out' events' code') :
    events = events' := by
  obtain ⟨pa, _, ca, ra⟩ := store_arguments first
  obtain ⟨pb, _, cb, rb⟩ := store_arguments second
  have inputs : Discv5.StoreBE.RISCV64.SamePublic m m' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pa, pb, a.dst, b.dst, same.dest]
    · change (Discv5.StoreBE.RISCV64.output m).size = (Discv5.StoreBE.RISCV64.output m').size
      rw [ca, cb, a.width, b.width]
    · have x := first.regs.gprs 2
      have y := second.regs.gprs 2
      change (m.regs.get? .x2).map id = some (current.reg 2) at x
      change (m'.regs.get? .x2).map id = some (current'.reg 2) at y
      rw [Option.map_id, a.sp, same.frame] at x
      rw [Option.map_id, b.sp] at y
      exact x.trans y.symm
    · rw [ra, rb, a.link, b.link]
  exact (_root_.RISCV64.discv5_store_be.equal.publicTrace _ _ _ _ _ _ _ _
    left.grant.entry right.grant.entry inputs left.call right.call).1

theorem SearchRun.public {child child' last last' a b}
    (entry : Entry layout ordinary p linked s initial) (entry' : Entry layout ordinary p linked t initial')
    (same : SamePublic s t)
    (left : SearchRun plan start p linked s initial m current child last out code a)
    (right : SearchRun plan' start' p linked t initial' m' current' child' last' out' code' b) :
    fullTrace p child (lookupBase linked) = fullTrace p child' (lookupBase linked) ∧
    lookupCode a = lookupCode b ∧ lookupAccess a = lookupAccess b := by
  have lin := lookup_inputs entry left.inputs.native left.inputs.resources left.args
  have rin := lookup_inputs entry' right.inputs.native right.inputs.resources right.args
  have publicArgs := same.lookup lin rin
  obtain ⟨x, _, doneX, _⟩ := left.result.serial
  obtain ⟨y, _, doneY, _⟩ := right.result.serial
  exact ⟨(_root_.RISCV64.discv5_node_find.equal.publicTrace _ _ _ _ _ _ _ _ _
    left.admitted.entry right.admitted.entry publicArgs doneX doneY).1,
    public_branch (left.result.pc.trans right.result.pc.symm)
      (same.lookupReturn left.result.result right.result.result)⟩

end Discv5.ChallengeNew.RISCV64
