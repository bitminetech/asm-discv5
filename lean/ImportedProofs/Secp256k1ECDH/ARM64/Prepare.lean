import ImportedProofs.Secp256k1ECDH.ARM64.Reject

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Word LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Poly1305.ARM64 (run_append)

def mulSite (s : State) := runDecoded prepareMul s
def mulEntry (s : State) := execute mulBranch (mulSite s)
def mulEvents (s : State) :=
  decodedEvents prepareMul s ++ [instructionObservation mulBranch (mulSite s)]

structure MulCall (base : Word) (s t : State) : Prop where
  pc : t.pc = mulBase base
  link : t.readReg64 .lr = base + 0xa4#64
  stack : t.sp = s.sp
  dest : t.readReg64 .x20 = s.readReg64 .x20
  source : t.readReg64 .x2 = s.sp + 32#64
  scalar : t.readReg64 .x1 = s.sp
  output : t.readReg64 .x0 = s.sp + 128#64
  memory : t.mem = writeLimbs s.mem s.sp (limbs s)
  live : t.status = .Running

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem site_ready {s : State} (aligned : s.spAligned = true)
    (write : WriteBlock s.mem s.sp) :
    let t := mulSite s
    t.pc = s.pc + 24#64 ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x2 = s.sp + 32#64 ∧
    t.readReg64 .x1 = s.sp ∧ t.readReg64 .x0 = s.sp + 128#64 ∧
    t.mem = writeLimbs s.mem s.sp (limbs s) := by
  simp only [mulSite, prepareMul, run_append]
  have captured := capture_effect s aligned write
  have args := mul_arguments (runDecoded captureScalar s)
  refine ⟨?_, args.stack.trans captured.sp, args.live.trans captured.live, args.output.trans captured.output,
    ?_, args.scalar.trans captured.sp, ?_, args.memory.trans captured.mem⟩
  · rw [args.pc, captured.pc, BitVec.add_assoc]; rfl
  · rw [args.peer, captured.sp]
  · rw [args.dst, captured.sp]

theorem prepare_replay {base : Word} {s : State} (pc : s.pc = base + 0x88#64)
    (live : s.status = .Running) (loaded : (program base).CodeLoaded s.mem)
    (aligned : s.spAligned = true) (write : WriteBlock s.mem s.sp) :
    LinkedExecution (images base) s (mulEvents s) (mulEntry s) ∧
      (mulEvents s).length = 7 ∧ MulCall base s (mulEntry s) := by
  obtain ⟨site, stack, active, dest, source, key, point, mem⟩ := site_ready aligned write
  have target : (mulSite s).pc = base + BitVec.ofNat 64 mulCall := by
    rw [site, pc, BitVec.add_assoc]; rfl
  have ready := active.trans live
  have opened := wrapper_fragment argument_code.1 pc loaded ready
  have jump := wrapper_one target (by decide) call_decoding.2.1 (opened.keeps_code loaded)
    (.call 0xb50#64) ready ready
  obtain ⟨child, link, same, saved⟩ := mul_branch _ _ target
  refine ⟨opened.append jump, ?_, child, link, saved.trans stack, dest, source, key, point, same.trans mem, ready⟩
  rw [mulEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  rfl

end Discv5.Imported.Secp256k1ECDH.ARM64
