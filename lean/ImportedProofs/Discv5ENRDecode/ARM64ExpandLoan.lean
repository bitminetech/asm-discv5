import ImportedProofs.Discv5ENRDecode.ARM64ExpandLoaded

namespace Discv5.ENRDecode.ARM64.Expand

open Arm64
open Crypto.Baseline (Region)
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.ARM64
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

structure Loan (s : State) : Prop where
  live : s.status = .Running
  room : 736 ≤ s.sp.toNat
  sp : s.sp.toNat % 16 = 0
  lr : (s.readReg64 .lr).toNat % 4 = 0
  key : (inputBuffer s).base.toNat % 8 = 0
  point : (outputBuffer s).base.toNat % 8 = 0
  input : Crypto.AES128GCMAE.ARM64.Readable s.mem (inputBuffer s)
  output : MutableMapping s.mem (outputBuffer s)
  stack : MutableMapping s.mem (stackBuffer s)
  stackInput : (stackBuffer s).Disjoint (inputBuffer s)
  stackOutput : (stackBuffer s).Disjoint (outputBuffer s)
  stackCode : (stackBuffer s).Disjoint (image s.pc)
  outputInput : (outputBuffer s).Disjoint (inputBuffer s)
  outputCode : (outputBuffer s).Disjoint (image s.pc)
  code : Loaded s.pc (s.readReg64 .lr) s.mem

def paint (s : State) := markMutable (stackBuffer s) (stackBuffer s)
def staged (s : State) := s.setMem (eagerOn (paint s) s.mem)

variable {s : State} {a : BitVec 64}

theorem Loan.key_clear (h : Loan s) (ha : (inputBuffer s).Contains a) :
    paint s a = false :=
  markMutable_clear (fun x => h.stackInput a ⟨x, ha⟩) (fun x => h.stackInput a ⟨x, ha⟩)

theorem Loan.image_clear (h : Loan s) (ha : (image s.pc).Contains a) :
    paint s a = false :=
  markMutable_clear (fun x => h.stackCode a ⟨x, ha⟩) (fun x => h.stackCode a ⟨x, ha⟩)

theorem Loan.output_clear (h : Loan s) (ha : (outputBuffer s).Contains a) :
    paint s a = false :=
  markMutable_clear (fun x => h.stackOutput a ⟨x, ha⟩) (fun x => h.stackOutput a ⟨x, ha⟩)

/-- Eagerness is used only for the supplier run. The actual call must replay
    the observed accesses on its original stack and destination. -/
theorem Loan.site (h : Loan s) : Site (staged s) := by
  have stack := h.stack.staged (paint := paint s) (fun _ hit => markMutable_true.mpr (.inl hit))
  have key := Discv5.ENRDecode.ARM64.Readable.staged h.input (fun _ hit => h.key_clear hit)
  have code := h.code.transfer (n := (staged s).mem) (fun _ hit => eagerOn_cells (.inl (h.image_clear hit)))
  exact ⟨h.live,code.alignment,h.room,h.sp,h.lr,h.key,h.point,⟨key.valid,key.bytes⟩,
    ⟨h.output.valid,fun a hit => (eagerOn_canWrite _ _ _ _).trans (h.output.write a hit)⟩,⟨stack.valid,stack.bytes⟩,⟨stack.valid,stack.writes⟩,
    ⟨code.reading.valid,code.reading.bytes⟩,h.stackInput,h.stackOutput,h.stackCode,
    h.outputInput,h.outputCode,code.code,code.literals⟩

theorem Loan.invocation (h : Loan s) : Invocation s.pc (staged s) :=
  h.site.invocation

end Discv5.ENRDecode.ARM64.Expand
