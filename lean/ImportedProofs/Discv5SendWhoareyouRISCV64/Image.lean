import Models.Discv5LoadBERISCV64

namespace Discv5.SendWhoareyou.RISCV64

open Discv5.LoadBE.RISCV64 (Encoding encodingAt)

def runnerWords : List Encoding := [
  .compressed 0x7159, .compressed 0xe006, .compressed 0xe422, .compressed 0xe826, .compressed 0xec4a,
  .compressed 0xf04e, .compressed 0xf452, .compressed 0xf856, .compressed 0xfc5a, .compressed 0xe0de,
  .compressed 0xe4e2, .compressed 0xe8e6, .compressed 0xecea, .compressed 0xf0ee, .compressed 0x8d2a,
  .compressed 0x84ae, .compressed 0x688d, .base 0xb0888893, .base 0x011d0933, .base 0x05090993,
  .base 0x02f00293, .base 0x00593823, .base 0x04800893, .base 0x01193023, .compressed 0x48e1,
  .base 0x01193423, .base 0x0009b823, .base 0x04800893, .base 0x0119b023, .compressed 0x48e1,
  .base 0x0119b423, .base 0x01890513, .base 0x05848593, .base 0x02f00613, .base 0xd0ffd0ef,
  .compressed 0x8526, .base 0x04848593, .compressed 0x864a, .compressed 0x86ce, .base 0x0f0030ef,
  .compressed 0x6889, .base 0xa7888893, .base 0x011d0a33, .base 0x03f00293, .base 0x005a3823,
  .base 0x51800893, .base 0x011a3023, .compressed 0x48e1, .base 0x011a3423, .base 0x018a0513,
  .base 0x04848593, .compressed 0x4641, .base 0xcd3fd0ef, .base 0x01898593, .base 0x02f00613,
  .base 0xcc7fd0ef, .compressed 0x856a, .base 0x02048593, .base 0xafcff0ef, .compressed 0x6082,
  .compressed 0x6422, .compressed 0x64c2, .compressed 0x6962, .compressed 0x7982, .compressed 0x7a22,
  .compressed 0x7ac2, .compressed 0x7b62, .compressed 0x6b86, .compressed 0x6c26, .compressed 0x6cc6,
  .compressed 0x6d66, .compressed 0x7d86, .compressed 0x6165, .compressed 0x8082]

def nodeWords : List Encoding := [
  .compressed 0x7159, .compressed 0xe006, .compressed 0xe422, .compressed 0xe826, .compressed 0xec4a,
  .compressed 0xf04e, .compressed 0xf452, .compressed 0xf856, .compressed 0xfc5a, .compressed 0xe0de,
  .compressed 0xe4e2, .compressed 0xe8e6, .compressed 0xecea, .compressed 0xf0ee, .compressed 0x8d2a,
  .compressed 0x84ae, .compressed 0x688d, .base 0xb0888893, .base 0x011d0933, .base 0x05090993,
  .base 0x02f00293, .base 0x00593823, .base 0x04800893, .base 0x01193023, .compressed 0x48e1,
  .base 0x01193423, .base 0x0009b823, .base 0x04800893, .base 0x0119b023, .compressed 0x48e1,
  .base 0x0119b423, .base 0x01890513, .base 0x05848593, .base 0x02f00613, .base 0xd0ffd0ef,
  .compressed 0x8526, .base 0x04848593, .compressed 0x864a, .compressed 0x86ce, .base 0x590030ef,
  .compressed 0x6889, .base 0xa7888893, .base 0x011d0a33, .base 0x03f00293, .base 0x005a3823,
  .base 0x51800893, .base 0x011a3023, .compressed 0x48e1, .base 0x011a3423, .base 0x018a0513,
  .base 0x04848593, .compressed 0x4641, .base 0xcd3fd0ef, .base 0x01898593, .base 0x02f00613,
  .base 0xcc7fd0ef, .compressed 0x856a, .base 0x02048593, .base 0xafcff0ef, .compressed 0x6082,
  .compressed 0x6422, .compressed 0x64c2, .compressed 0x6962, .compressed 0x7982, .compressed 0x7a22,
  .compressed 0x7ac2, .compressed 0x7b62, .compressed 0x6b86, .compressed 0x6c26, .compressed 0x6cc6,
  .compressed 0x6d66, .compressed 0x7d86, .compressed 0x6165, .compressed 0x8082]

def archiveWords : List Encoding := [
  .compressed 0x7159, .compressed 0xe006, .compressed 0xe422, .compressed 0xe826, .compressed 0xec4a,
  .compressed 0xf04e, .compressed 0xf452, .compressed 0xf856, .compressed 0xfc5a, .compressed 0xe0de,
  .compressed 0xe4e2, .compressed 0xe8e6, .compressed 0xecea, .compressed 0xf0ee, .compressed 0x8d2a,
  .compressed 0x84ae, .compressed 0x688d, .base 0xb0888893, .base 0x011d0933, .base 0x05090993,
  .base 0x02f00293, .base 0x00593823, .base 0x04800893, .base 0x01193023, .compressed 0x48e1,
  .base 0x01193423, .base 0x0009b823, .base 0x04800893, .base 0x0119b023, .compressed 0x48e1,
  .base 0x0119b423, .base 0x01890513, .base 0x05848593, .base 0x02f00613, .base 0x00000097,
  .base 0x000080e7, .compressed 0x8526, .base 0x04848593, .compressed 0x864a, .compressed 0x86ce,
  .base 0x00000097, .base 0x000080e7, .compressed 0x6889, .base 0xa7888893, .base 0x011d0a33,
  .base 0x03f00293, .base 0x005a3823, .base 0x51800893, .base 0x011a3023, .compressed 0x48e1,
  .base 0x011a3423, .base 0x018a0513, .base 0x04848593, .compressed 0x4641, .base 0x00000097,
  .base 0x000080e7, .base 0x01898593, .base 0x02f00613, .base 0x00000097, .base 0x000080e7,
  .compressed 0x856a, .base 0x02048593, .base 0x00000097, .base 0x000080e7, .compressed 0x6082,
  .compressed 0x6422, .compressed 0x64c2, .compressed 0x6962, .compressed 0x7982, .compressed 0x7a22,
  .compressed 0x7ac2, .compressed 0x7b62, .compressed 0x6b86, .compressed 0x6c26, .compressed 0x6cc6,
  .compressed 0x6d66, .compressed 0x7d86, .compressed 0x6165, .compressed 0x8082]

def runnerBytes : List (BitVec 8) := runnerWords.flatMap Encoding.bytes
def nodeBytes : List (BitVec 8) := nodeWords.flatMap Encoding.bytes
def archiveBytes : List (BitVec 8) := archiveWords.flatMap Encoding.bytes

def extent : Nat := 214

def linkedCallSites : List Nat := [98, 112, 158, 170, 180]
def archiveCallSites : List Nat := [98, 116, 166, 182, 196]

theorem image_extents :
    runnerBytes.length = extent ∧ nodeBytes.length = extent ∧ archiveBytes.length = extent + 20 := by
  decide +kernel

def jalOffset (word : BitVec 32) : BitVec 64 :=
  let imm := word.extractLsb' 31 1 ++ word.extractLsb' 12 8 ++
    word.extractLsb' 20 1 ++ word.extractLsb' 21 10 ++ 0#1
  imm.signExtend 64

def linkOffsets (bytes : List (BitVec 8)) : Option (List (BitVec 64)) :=
  linkedCallSites.mapM fun site => do
    let .base word ← encodingAt bytes site | none
    guard (word.extractLsb' 0 12 = 0x0ef#12)
    pure (BitVec.ofNat 64 site + jalOffset word)

def archiveUnrelocated (bytes : List (BitVec 8)) : Bool :=
  archiveCallSites.all fun site =>
    encodingAt bytes site == some (.base 0x00000097) &&
    encodingAt bytes (site + 4) == some (.base 0x000080e7)

theorem archive_calls : archiveUnrelocated archiveBytes = true := by decide +kernel

theorem runner_links :
    linkOffsets runnerBytes = some [-8848#64, 12640#64, -8848#64, -8848#64, -3152#64] := by
  decide +kernel

theorem node_links :
    linkOffsets nodeBytes = some [-8848#64, 13824#64, -8848#64, -8848#64, -3152#64] := by
  decide +kernel

theorem same_body_without_calls :
    (runnerWords.filter fun i => match i with
      | .compressed _ => true
      | .base word => word.extractLsb' 0 12 != 0x0ef#12) =
    (nodeWords.filter fun i => match i with
      | .compressed _ => true
      | .base word => word.extractLsb' 0 12 != 0x0ef#12) := by
  decide +kernel

end Discv5.SendWhoareyou.RISCV64
