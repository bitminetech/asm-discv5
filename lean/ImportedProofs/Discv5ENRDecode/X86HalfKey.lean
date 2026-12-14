import ImportedProofs.Discv5ENRDecode.X86HalfMatch

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)
open Portable (wireRowBytes)

def twoBytes (a b : UInt8) : ByteArray := ⟨#[a,b]⟩

theorem two_bytes_eq (wire : ByteArray) (row : Record) (width : row.length = 2)
    (fit : row.offset + 2 ≤ wire.size) (a b : UInt8) :
    wireRowBytes wire row = twoBytes a b ↔ wire.data[row.offset]! = a ∧ wire.data[row.offset+1]! = b := by
  have bound : row.offset + row.length ≤ wire.size := by omega
  have same : (wireRowBytes wire row).data.toList =
      [wire.data[row.offset]!, wire.data[row.offset+1]!] := by
    rw [← row_bytes bound, rowBytes, width]
    rfl
  constructor
  · intro eq
    rw [eq] at same
    change [a,b] = _ at same
    exact List.cons.inj same.symm |>.imp_right fun h => (List.cons.inj h).1
  · rintro ⟨rfl,rfl⟩
    apply ByteArray.ext
    exact Array.toList_inj.mp same

theorem is_id (wire : ByteArray) (key : Record) (width : key.length = 2)
    (fit : key.offset + key.length ≤ wire.size) :
    matchesName .w (halfValue (wireHalf wire key.offset)) 0 = true ↔
      wireRowBytes wire key = twoBytes 0x69 0x64 := by
  rw [matched_half _ _ _ (by decide), two_bytes_eq _ _ width (by omega)]
  rfl

theorem is_ip (wire : ByteArray) (key : Record) (width : key.length = 2)
    (fit : key.offset + key.length ≤ wire.size) :
    matchesName .w (halfValue (wireHalf wire key.offset)) 4 = true ↔
      wireRowBytes wire key = twoBytes 0x69 0x70 := by
  rw [matched_half _ _ _ (by decide), two_bytes_eq _ _ width (by omega)]
  rfl

theorem is_v4 (wire : ByteArray) (value : Record) (width : value.length = 2)
    (fit : value.offset + value.length ≤ wire.size) :
    matchesName .w (halfValue (wireHalf wire value.offset)) 2 = true ↔
      wireRowBytes wire value = twoBytes 0x76 0x34 := by
  rw [matched_half _ _ _ (by decide), two_bytes_eq _ _ width (by omega)]
  rfl

end Discv5.ENRDecode.X86_64
