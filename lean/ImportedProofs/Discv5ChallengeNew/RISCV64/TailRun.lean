import ImportedProofs.Discv5ChallengeNew.RISCV64.ReturnRun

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

open Discv5.StoreBE.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "StoreMap" => Discv5.StoreBE.RISCV64.Placement
variable {store : StoreMap}

def tailCode (middle : List instruction) (t : CPU) (storeCode : List instruction) :=
  searchCode middle t ++ (storeCode ++ returnCode)

def TailTrace (plan : Timeline layout ordinary) (start : Nat) (p : Placement) (store : StoreMap)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU)
    (out : RegisterMachine) (code : List instruction) (final : CPU) : Prop :=
  ∃ child returned callee middle t last written events storeCode,
    SearchRun plan start p linked s initial m current child returned callee middle t ∧
    StoreRun plan (start + (searchCode middle t).length) store linked s initial callee
      (beforeStore linked t) last written events storeCode ∧
    let beforeRet := afterLookup layout last (beforeStore linked t)
    ExecutionAt plan (s.reg 1) (start + (searchCode middle t).length + storeCode.length)
      written returnCode out ∧ Restored s beforeRet ∧ final = returnCPU beforeRet ∧
      code = tailCode middle t storeCode

structure TailRun (plan : Timeline layout ordinary) (start : Nat) (p : Placement) (store : StoreMap)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU)
    (out : RegisterMachine) (code : List instruction) (final : CPU) : Prop where
  trace : TailTrace plan start p store linked s initial m current out code final
  execution : ExecutionAt plan (s.reg 1) start m code out
  halt : out.regs.get? .PC = some (s.reg 1)
  effects : NativeEffects m out
  state : CallerState layout ordinary linked s initial out final
  length : code.length ≤ 133596
  sequence : BytesAt final.mem (s.reg 11 + 127#64) (Discv5.StoreBE.ethlibEncode (knownSequence (cpuInput s)) 8)
  retain : ∀ a, ¬ (findFrame s).Contains a → ¬ (sequenceRegion s).Contains a →
    final.mem.read8 a = current.mem.read8 a

theorem tail_run (entry : Entry layout ordinary p linked s initial)
    (platform : FindPlatform linked s p initial ordinary) (images : FindImages linked s)
    (storePlatform : StorePlatform layout ordinary linked s initial store) (image : StoreImage linked s)
    (align : (cpuRoot s).toNat % 8 = 0)
    (before : CallerState layout ordinary linked s initial m current)
    (args : SearchInputs linked s current) (saved : SavedFrame s current)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ out code final, TailRun plan start p store linked s initial m current out code final := by
  obtain ⟨child, returned, callee, middle, t, search⟩ :=
    search_run entry platform images align before args plan start
  let atStore := start + (searchCode middle t).length
  obtain ⟨last, written, events, storeCode, encoded⟩ :=
    store_run entry storePlatform image search.state search.store plan atStore
  have spills : SavedFrame s (afterLookup layout last (beforeStore linked t)) := by
    intro a cell
    have inStack := (stack_geometry entry.stackDepth entry.stackAligned).2.2.2 _ cell
    have away := (tail_frames entry).1 a inStack
    have other : ¬ (sequenceRegion s).Contains a :=
      fun hit => away ((sequence_region entry.slotFits).2 a hit)
    have safe : ¬ (findFrame s).Contains a := fun h => (tail_frames entry).2.2.2.1 a h cell
    exact (encoded.post.kept a other).trans ((search.kept a safe).trans (saved a cell))
  obtain ⟨out, finish, state, restored, halt, eff⟩ :=
    return_run entry encoded.state encoded.post.pc encoded.post.sp spills plan (atStore + storeCode.length)
  refine ⟨out, tailCode middle t storeCode, _, ⟨_, _, _, _, _, _, _, _, _, search, encoded, finish,
    restored, rfl, rfl⟩, search.execution.append (encoded.execution.append finish), halt,
    (search.effects.trans encoded.effects).trans eff, state, ?_, ?_, ?_⟩
  · rw [tailCode, List.length_append, List.length_append, encoded.length, encoded.cost,
      show returnCode.length = 15 from rfl]
    exact Nat.add_le_add_right search.bound _
  · rw [restored.memory]
    exact encoded.post.bytes
  · intro a safe other
    rw [restored.memory, encoded.post.kept a other, search.kept a safe]

end Discv5.ChallengeNew.RISCV64
