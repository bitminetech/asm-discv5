import ImportedProofs.Secp256k1PointMul.RISCV64.Code
import ImportedProofs.Secp256k1PointAdd.RISCV64.Replay
import ImportedProofs.Secp256k1PointDouble.RISCV64.Replay

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (Region)

inductive Image where
  | wrapper
  | add (i : Secp256k1PointAdd.RISCV64.Image)
  | double (i : Secp256k1PointDouble.RISCV64.Image)

def addBase (base : Addr) : Addr := base + BitVec.ofNat 64 addOffset
def doubleBase (base : Addr) : Addr := base + BitVec.ofNat 64 doubleOffset

def familyAt (base : Addr) : Images Image where
  bytes
    | .wrapper => instructions
    | .add i => (Secp256k1PointAdd.RISCV64.familyAt (addBase base)).bytes i
    | .double i => (Secp256k1PointDouble.RISCV64.familyAt (doubleBase base)).bytes i
  address
    | .wrapper => base
    | .add i => (Secp256k1PointAdd.RISCV64.familyAt (addBase base)).address i
    | .double i => (Secp256k1PointDouble.RISCV64.familyAt (doubleBase base)).address i
  decoder
    | .wrapper => decodeChunk
    | .add i => (Secp256k1PointAdd.RISCV64.familyAt (addBase base)).decoder i
    | .double i => (Secp256k1PointDouble.RISCV64.familyAt (doubleBase base)).decoder i

def imageRegion (base : Addr) (i : Image) : Region :=
  ⟨(familyAt base).address i, byteLength ((familyAt base).bytes i)⟩

def fetchRegion (base : Addr) (i : Image) : Region :=
  ⟨(familyAt base).address i, byteLength ((familyAt base).bytes i) + 2⟩

theorem embed_add {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (Secp256k1PointAdd.RISCV64.familyAt (addBase base)) s events t) :
    Replay (familyAt base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t i op events fetched permits _ ih =>
    exact Replay.step (images := familyAt base) (r := Image.add i) fetched permits ih

theorem embed_double {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay (Secp256k1PointDouble.RISCV64.familyAt (doubleBase base)) s events t) :
    Replay (familyAt base) s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t i op events fetched permits _ ih =>
    exact Replay.step (images := familyAt base) (r := Image.double i) fetched permits ih

theorem add_loaded {base : Addr} {s : CPU} (linked : Loaded (familyAt base) s.mem) :
    Loaded (Secp256k1PointAdd.RISCV64.familyAt (addBase base)) s.mem :=
  ⟨fun i => linked.bytes (.add i), fun i => linked.readOnly (.add i)⟩

theorem double_loaded {base : Addr} {s : CPU} (linked : Loaded (familyAt base) s.mem) :
    Loaded (Secp256k1PointDouble.RISCV64.familyAt (doubleBase base)) s.mem :=
  ⟨fun i => linked.bytes (.double i), fun i => linked.readOnly (.double i)⟩

end Discv5.Imported.Secp256k1PointMul.RISCV64
