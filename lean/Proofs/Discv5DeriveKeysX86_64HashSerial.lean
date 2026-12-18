import Proofs.Discv5DeriveKeysX86_64HashResume

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (extract extractCallee extractFrame ExtractCall extractReturnSlot extractCodeRegion ExtractTextRights)
open X86
open Crypto.X86_64 (byteView imageRegion ImageLoaded byteView_read64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

open Crypto.HKDFSHA256.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event)

private theorem entry_events (s : Cpu) (live : s.ms = none) :
    rangeEvents extractEntryCode s = extractEntryEvents s.rip (s.regs.get .rsp) := by
  have address : (enterStack s).regs.get .rsp - 8#64 = s.regs.get .rsp - 16#64 := by
    rw [enterStack_rsp s live, BitVec.sub_sub]
    rfl
  change [(s.rip, extractEntryCode[0]!, []),
    ((enterStack s).rip, extractEntryCode[1]!, ([⟨true, (enterStack s).regs.get .rsp - 8#64, 8⟩] : List DataAccess))] = _
  rw [address, enterStack_PC s live]
  rfl

private theorem return_events (s : Cpu) (live : s.ms = none) :
    rangeEvents extractReturnCode s = extractReturnEvents s.rip (s.regs.get .rsp) := by
  let middle := step ⟨.bin .add .q (.reg .rsp) (.imm 8#64), 4⟩ s
  change [(s.rip, extractReturnCode[0]!, []),
    (middle.rip, extractReturnCode[1]!, ([⟨false, middle.regs.get .rsp, 8⟩] : List DataAccess))] = _
  dsimp only [middle]
  rw [release_step _ _ _ live]
  simp [extractReturnEvents, staticEvents, extractReturnCode, releaseFrame, Regs.get_set_same,
    Crypto.HMACSHA256.X86_64.rangeAddresses]

def extractionLimit (c : ExtractInvocation base) :=
  entryStepBound c.salt.bytes.size c.ikm.bytes.size + 4

structure Extraction (c : ExtractInvocation base) (v : Cpu) (events : List Event) : Prop where
  run : LinkedExecution base c.authority c.state events v
  result : ExtractResult base c.state v c.salt c.ikm c.capacity (fun _ => True)
  bound : events.length ≤ extractionLimit c
  trace : events = c.events

theorem extraction (c : ExtractInvocation base) : ∃ v events, Extraction c v events := by
  let s := c.state
  obtain ⟨serial, middle, ran, result, stack, resume, live⟩ := extract_serial c.caller
  unfold extractEvents at ran
  rw [entry_events s c.caller.live, return_events middle live, c.caller.pc, stack, resume] at ran
  refine ⟨serial, c.events, ran, result, ?_, rfl⟩
  have bound := entry_native_step_bound base (extractCallee base c.state) c.salt c.ikm c.capacity
  simp only [ExtractInvocation.events, List.length_append, extractionLimit]
  have first : (extractEntryEvents (routineAddress base extract) (c.state.regs.get .rsp)).length = 2 := rfl
  have last : (extractReturnEvents (routineAddress base extract + 9#64)
      (c.state.regs.get .rsp - 8#64)).length = 2 := rfl
  omega

end Discv5.DeriveKeys.X86_64
