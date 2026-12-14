import ImportedProofs.Discv5ChallengeNew.RISCV64.SecondDraw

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

open Discv5.Reseed.RISCV64 (read64_of_bytes)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem TailRun.returns (entry : Entry layout ordinary p linked s initial)
    (tail : TailRun plan start p store linked s initial m current out code t)
    (fields : WithIDNonce s current)
    (count : current.mem.read64 (cpuRoot s + 144#64) = (cpuInput s).randomCounter + 2#64) :
    SlotResult s t := by
  obtain ⟨stackSlot, stackCount, slotCount, _, below⟩ := tail_frames entry
  have keep (i : Nat) (hi : i < 136) (other : i < 127 ∨ 135 ≤ i) :
      t.mem.read8 (cell s i) = current.mem.read8 (cell s i) := by
    apply tail.retain
    · exact fun h => stackSlot _ (below _ h) (cell_in entry.slotFits hi)
    · change ¬(part s 127 8).Contains (cell s i)
      rw [part_contains entry.slotFits (by decide) hi]
      omega
  have preserved : Retains s current t 127 :=
    ⟨fun i hi => keep i (by omega) (.inl hi), keep 135 (by decide) (.inr (by decide))⟩
  apply complete_slot (fields.lift preserved (by decide)) tail.sequence
  apply Eq.trans _ count
  apply read64_of_bytes
  intro i
  have held := region_contains_offset _ entry.counterFits i.val i.isLt
  exact tail.retain _ (fun h => stackCount _ (below _ h) held)
    (fun h => slotCount _ ((sequence_region entry.slotFits).2 _ h) held)

def budget := 485 + drawCost + 144 + (8 + drawCost) + 133596

def FullTrace (plan : Timeline layout ordinary) (p : Placement) (copy : CopyMap)
    (store : Discv5.StoreBE.RISCV64.Placement) (linked : LinkedImage) (s : CPU)
    (initial out : RegisterMachine) (code : List instruction) (t : CPU) : Prop :=
  ∃ a front u b head v c body w tail,
    FirstRun plan 0 copy linked s initial a front u ∧
    HeaderRun plan (0 + front.length) copy linked s initial a u b head v ∧
    SecondRun plan (0 + front.length + head.length) copy linked s initial b v c body w ∧
    TailRun plan (0 + front.length + head.length + body.length) p store linked s initial c w out tail t ∧
    code = front ++ (head ++ (body ++ tail))

structure FullRun (plan : Timeline layout ordinary) (p : Placement) (copy : CopyMap)
    (store : Discv5.StoreBE.RISCV64.Placement) (linked : LinkedImage) (s : CPU)
    (initial out : RegisterMachine) (code : List instruction) (t : CPU) : Prop where
  trace : FullTrace plan p copy store linked s initial out code t
  execution : ExecutionAt plan (s.reg 1) 0 initial code out
  halt : out.regs.get? .PC = some (s.reg 1)
  effects : NativeEffects initial out
  state : CallerState layout ordinary linked s initial out t
  bound : code.length ≤ budget
  result : SlotResult s t

theorem full_run (ctx : Context layout ordinary p copy store linked s initial)
    (plan : Timeline layout ordinary) :
    ∃ out code t, FullRun plan p copy store linked s initial out code t := by
  obtain ⟨a, front, u, first⟩ := first_run ctx plan 0
  obtain ⟨b, head, v, header⟩ := header_run ctx first.state first.pc first.locals
    first.fields first.saved plan (0 + front.length)
  obtain ⟨c, body, w, second⟩ := second_run ctx header.state header.pc header.cursor header.locals
    header.fields header.saved (header.count.trans first.count) plan (0 + front.length + head.length)
  obtain ⟨out, tail, t, finish⟩ := tail_run ctx.entry ctx.find ctx.findImages ctx.storePlatform ctx.storeImage
    ctx.stateAligned second.state second.args second.saved plan (0 + front.length + head.length + body.length)
  refine ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, _, _, first, header, second, finish, rfl⟩,
    first.execution.append (header.execution.append (second.execution.append finish.execution)), finish.halt,
    ((first.effects.trans header.effects).trans second.effects).trans finish.effects, finish.state, ?_,
    finish.returns ctx.entry second.fields second.count⟩
  simp only [List.length_append, first.length, header.length, second.length, budget]
  have bound := finish.length
  omega

theorem full_unique {other : List instruction} {last : RegisterMachine}
    (result : FullRun plan p copy store linked s initial out code t)
    (run : Actual plan (s.reg 1) 0 initial other last)
    (halt : last.regs.get? .PC = some (s.reg 1)) : code = other ∧ out = last :=
  Actual.unique result.execution.native result.halt run halt

end Discv5.ChallengeNew.RISCV64
