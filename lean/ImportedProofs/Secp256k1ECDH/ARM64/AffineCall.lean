import ImportedProofs.Secp256k1ECDH.ARM64.Product

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Word LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Poly1305.ARM64 (run_append)

def affineSite (s : State) := runDecoded prepareAffine s
def affineEntry (s : State) := execute affineBranch (affineSite s)
def affineEvents (s : State) :=
  decodedEvents prepareAffine s ++ [instructionObservation affineBranch (affineSite s)]

structure AffineCall (base : Word) (s t : State) : Prop where
  pc : t.pc = affineBase base
  link : t.readReg64 .lr = base + 0xb0#64
  stack : t.sp = s.sp
  dest : t.readReg64 .x20 = s.readReg64 .x20
  source : t.readReg64 .x1 = s.sp + 128#64
  output : t.readReg64 .x0 = s.sp + 224#64
  memory : t.mem = s.mem
  live : t.status = .Running

theorem affine_replay {base : Word} {s : State} (pc : s.pc = base + 0xa4#64)
    (live : s.status = .Running) (loaded : (program base).CodeLoaded s.mem) :
    LinkedExecution (images base) s (affineEvents s) (affineEntry s) ∧
      (affineEvents s).length = 3 ∧ AffineCall base s (affineEntry s) := by
  have args := affine_arguments s
  have target : (affineSite s).pc = base + BitVec.ofNat 64 affineCall := by
    rw [affineSite, args.pc, pc, BitVec.add_assoc]; rfl
  have ready := args.live.trans live
  have opened := wrapper_fragment argument_code.2 pc loaded ready
  have jump := wrapper_one target (by decide) call_decoding.2.2 (opened.keeps_code loaded)
    (.call 0x12c4#64) ready ready
  obtain ⟨child, link, same, saved⟩ := affine_branch _ _ target
  refine ⟨opened.append jump, ?_, child, link, saved.trans args.stack, args.output, args.point,
    args.dst, same.trans args.memory, ready⟩
  rw [affineEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  rfl

end Discv5.Imported.Secp256k1ECDH.ARM64
