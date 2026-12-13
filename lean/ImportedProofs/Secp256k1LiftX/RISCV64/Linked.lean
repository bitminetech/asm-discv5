import ImportedProofs.Secp256k1LiftX.RISCV64.Exit
import Proofs.P256ModPow.RISCVReplay
import Models.ModularAddImage
import Models.ModularSubImage

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations)
open Crypto.P256.ModPow.RISCV64 (run decodeChunk)

set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

inductive Routine where
  | lift | power | multiply | add | subtract
  deriving DecidableEq

def Routine.offset : Routine → Nat
  | .lift => 0
  | .power => 0x960
  | .multiply => 0xa30
  | .add => 0xeb0
  | .subtract => 0xfa0

def Routine.bytes : Routine → List (Array UInt8)
  | .lift => instructions
  | .power => Crypto.P256.ModPow.RISCV64.instructions
  | .multiply => Crypto.P256.ModMul.RISCV64.instructions
  | .add => Crypto.P256.ModAdd.RISCV64.instructions
  | .subtract => Crypto.P256.ModSub.RISCV64.instructions

def Routine.decoder : Routine → Array UInt8 → Option Op
  | .multiply => (Crypto.P256.ModPow.RISCV64.imagesAt 0).decoder .multiply
  | _ => decodeChunk

def images (base : Addr) : Images Routine :=
  ⟨Routine.bytes, fun r => base + BitVec.ofNat 64 r.offset, Routine.decoder⟩

def setup : List Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2,
    scalar (.auipc 27 0x1000#64) 4, scalar (.addi 27 27 72#64) 4, scalar (.addi 10 0 5#64) 2]

theorem tag_site_checked (base : Addr) : checkFragment (images base) .lift 0x2a tagCode = true := by
  change checkFragment (images 0) .lift 0x2a tagCode = true
  decide +kernel

theorem coordinate_site_checked (base : Addr) :
    checkFragment (images base) .lift 0x38 coordinateCode = true := by
  change checkFragment (images 0) .lift 0x38 coordinateCode = true
  decide +kernel

theorem frame_sites_checked (base : Addr) :
    checkFragment (images base) .lift 0 enterCode = true ∧
      checkFragment (images base) .lift 28 setup = true ∧
      checkFragment (images base) .lift 0x2a8 leaveCode = true := by
  change checkFragment (images 0) .lift 0 enterCode = true ∧
    checkFragment (images 0) .lift 28 setup = true ∧
    checkFragment (images 0) .lift 0x2a8 leaveCode = true
  decide +kernel

theorem power_uses_multiply (base : Addr) :
    (images base).address .power + BitVec.ofNat 64 Crypto.P256.ModPow.RISCV64.multiplierOffset =
      (images base).address .multiply := by
  simp only [images, Routine.offset, BitVec.add_assoc]
  rfl

structure Grants (base : Addr) (s : CPU) : Prop where
  loaded : Loaded (images base) s.mem
  executable : CodeGrants instructions base s

theorem Grants.replay {base : Addr} {s : CPU} {offset : Nat} {ops : List Op}
    (g : Grants base s) (checked : checkFragment (images base) .lift offset ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 offset) (data : DataGrants ops s) :
    Replay (images base) s (observations ops s) (run ops s) := by
  have located : s.pc = (images base).address .lift + BitVec.ofNat 64 offset := by
    simpa only [images, Routine.offset, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pc
  exact fragment_replay checked located g.loaded (by
    simpa only [images, Routine.offset, Routine.bytes, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using g.executable) data

end Discv5.Imported.Secp256k1LiftX.RISCV64
