import ImportedProofs.Discv5SendWhoareyouRISCV64.Image
import ImportedProofs.Discv5ReseedRISCV64.UserDecode
import Proofs.AES128CTR.RISCV64SailSites

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.AES128CTR.RISCV64 (decodeChunk validAES)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def runnerChunks : List (Array UInt8) :=
  runnerWords.map fun encoding => (encoding.bytes.map UInt8.ofBitVec).toArray

def nodeChunks : List (Array UInt8) :=
  nodeWords.map fun encoding => (encoding.bytes.map UInt8.ofBitVec).toArray

theorem runner_decodes :
    runnerChunks.all (fun chunk => (decodeChunk chunk).any validAES) = true := by
  decide +kernel

theorem node_decodes :
    nodeChunks.all (fun chunk => (decodeChunk chunk).any validAES) = true := by
  decide +kernel

open LeanRV64D.Functions

set_option linter.unusedSimpArgs false

private theorem chunk_list_length :
    runnerChunks.length = 74 ∧ nodeChunks.length = 74 := by decide +kernel

private theorem runner_certificate_0 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 0 := by
  reseed_sail_decode16 (0x7159#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[0]!)

private theorem runner_certificate_1 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 1 := by
  reseed_sail_decode16 (0xe006#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[1]!)

private theorem runner_certificate_2 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 2 := by
  reseed_sail_decode16 (0xe422#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[2]!)

private theorem runner_certificate_3 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 3 := by
  reseed_sail_decode16 (0xe826#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[3]!)

private theorem runner_certificate_4 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 4 := by
  reseed_sail_decode16 (0xec4a#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[4]!)

private theorem runner_certificate_5 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 5 := by
  reseed_sail_decode16 (0xf04e#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[5]!)

private theorem runner_certificate_6 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 6 := by
  reseed_sail_decode16 (0xf452#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[6]!)

private theorem runner_certificate_7 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 7 := by
  reseed_sail_decode16 (0xf856#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[7]!)

private theorem runner_certificate_8 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 8 := by
  reseed_sail_decode16 (0xfc5a#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[8]!)

private theorem runner_certificate_9 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 9 := by
  reseed_sail_decode16 (0xe0de#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[9]!)

private theorem runner_certificate_10 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 10 := by
  reseed_sail_decode16 (0xe4e2#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[10]!)

private theorem runner_certificate_11 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 11 := by
  reseed_sail_decode16 (0xe8e6#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[11]!)

private theorem runner_certificate_12 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 12 := by
  reseed_sail_decode16 (0xecea#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[12]!)

private theorem runner_certificate_13 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 13 := by
  reseed_sail_decode16 (0xf0ee#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[13]!)

private theorem runner_certificate_14 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 14 := by
  reseed_sail_decode16 (0x8d2a#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[14]!)

private theorem runner_certificate_15 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 15 := by
  reseed_sail_decode16 (0x84ae#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[15]!)

private theorem runner_certificate_16 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 16 := by
  reseed_sail_decode16 (0x688d#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[16]!)

private theorem runner_certificate_17 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 17 := by
  reseed_sail_decode32 (0xb0888893#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[17]!)

private theorem runner_certificate_18 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 18 := by
  reseed_sail_decode32 (0x011d0933#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[18]!)

private theorem runner_certificate_19 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 19 := by
  reseed_sail_decode32 (0x05090993#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[19]!)

private theorem runner_certificate_20 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 20 := by
  reseed_sail_decode32 (0x02f00293#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[20]!)

private theorem runner_certificate_21 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 21 := by
  reseed_sail_decode32 (0x00593823#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[21]!)

private theorem runner_certificate_22 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 22 := by
  reseed_sail_decode32 (0x04800893#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[22]!)

private theorem runner_certificate_23 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 23 := by
  reseed_sail_decode32 (0x01193023#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[23]!)

private theorem runner_certificate_24 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 24 := by
  reseed_sail_decode16 (0x48e1#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[24]!)

private theorem runner_certificate_25 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 25 := by
  reseed_sail_decode32 (0x01193423#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[25]!)

private theorem runner_certificate_26 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 26 := by
  reseed_sail_decode32 (0x0009b823#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[26]!)

private theorem runner_certificate_27 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 27 := by
  reseed_sail_decode32 (0x04800893#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[27]!)

private theorem runner_certificate_28 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 28 := by
  reseed_sail_decode32 (0x0119b023#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[28]!)

private theorem runner_certificate_29 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 29 := by
  reseed_sail_decode16 (0x48e1#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[29]!)

private theorem runner_certificate_30 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 30 := by
  reseed_sail_decode32 (0x0119b423#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[30]!)

private theorem runner_certificate_31 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 31 := by
  reseed_sail_decode32 (0x01890513#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[31]!)

private theorem runner_certificate_32 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 32 := by
  reseed_sail_decode32 (0x05848593#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[32]!)

private theorem runner_certificate_33 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 33 := by
  reseed_sail_decode32 (0x02f00613#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[33]!)

private theorem runner_certificate_34 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 34 := by
  reseed_sail_decode32 (0xd0ffd0ef#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[34]!)

private theorem runner_certificate_35 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 35 := by
  reseed_sail_decode16 (0x8526#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[35]!)

private theorem runner_certificate_36 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 36 := by
  reseed_sail_decode32 (0x04848593#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[36]!)

private theorem runner_certificate_37 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 37 := by
  reseed_sail_decode16 (0x864a#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[37]!)

private theorem runner_certificate_38 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 38 := by
  reseed_sail_decode16 (0x86ce#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[38]!)

private theorem runner_certificate_39 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 39 := by
  reseed_sail_decode32 (0x110030ef#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[39]!)

private theorem runner_certificate_40 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 40 := by
  reseed_sail_decode16 (0x6889#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[40]!)

private theorem runner_certificate_41 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 41 := by
  reseed_sail_decode32 (0xa7888893#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[41]!)

private theorem runner_certificate_42 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 42 := by
  reseed_sail_decode32 (0x011d0a33#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[42]!)

private theorem runner_certificate_43 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 43 := by
  reseed_sail_decode32 (0x03f00293#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[43]!)

private theorem runner_certificate_44 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 44 := by
  reseed_sail_decode32 (0x005a3823#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[44]!)

private theorem runner_certificate_45 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 45 := by
  reseed_sail_decode32 (0x51800893#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[45]!)

private theorem runner_certificate_46 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 46 := by
  reseed_sail_decode32 (0x011a3023#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[46]!)

private theorem runner_certificate_47 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 47 := by
  reseed_sail_decode16 (0x48e1#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[47]!)

private theorem runner_certificate_48 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 48 := by
  reseed_sail_decode32 (0x011a3423#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[48]!)

private theorem runner_certificate_49 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 49 := by
  reseed_sail_decode32 (0x018a0513#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[49]!)

private theorem runner_certificate_50 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 50 := by
  reseed_sail_decode32 (0x04848593#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[50]!)

private theorem runner_certificate_51 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 51 := by
  reseed_sail_decode16 (0x4641#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[51]!)

private theorem runner_certificate_52 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 52 := by
  reseed_sail_decode32 (0xcd3fd0ef#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[52]!)

private theorem runner_certificate_53 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 53 := by
  reseed_sail_decode32 (0x01898593#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[53]!)

private theorem runner_certificate_54 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 54 := by
  reseed_sail_decode32 (0x02f00613#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[54]!)

private theorem runner_certificate_55 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 55 := by
  reseed_sail_decode32 (0xcc7fd0ef#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[55]!)

private theorem runner_certificate_56 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 56 := by
  reseed_sail_decode16 (0x856a#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[56]!)

private theorem runner_certificate_57 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 57 := by
  reseed_sail_decode32 (0x02048593#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[57]!)

private theorem runner_certificate_58 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 58 := by
  reseed_sail_decode32 (0xafcff0ef#32) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[58]!)

private theorem runner_certificate_59 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 59 := by
  reseed_sail_decode16 (0x6082#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[59]!)

private theorem runner_certificate_60 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 60 := by
  reseed_sail_decode16 (0x6422#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[60]!)

private theorem runner_certificate_61 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 61 := by
  reseed_sail_decode16 (0x64c2#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[61]!)

private theorem runner_certificate_62 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 62 := by
  reseed_sail_decode16 (0x6962#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[62]!)

private theorem runner_certificate_63 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 63 := by
  reseed_sail_decode16 (0x7982#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[63]!)

private theorem runner_certificate_64 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 64 := by
  reseed_sail_decode16 (0x7a22#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[64]!)

private theorem runner_certificate_65 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 65 := by
  reseed_sail_decode16 (0x7ac2#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[65]!)

private theorem runner_certificate_66 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 66 := by
  reseed_sail_decode16 (0x7b62#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[66]!)

private theorem runner_certificate_67 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 67 := by
  reseed_sail_decode16 (0x6b86#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[67]!)

private theorem runner_certificate_68 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 68 := by
  reseed_sail_decode16 (0x6c26#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[68]!)

private theorem runner_certificate_69 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 69 := by
  reseed_sail_decode16 (0x6cc6#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[69]!)

private theorem runner_certificate_70 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 70 := by
  reseed_sail_decode16 (0x6d66#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[70]!)

private theorem runner_certificate_71 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 71 := by
  reseed_sail_decode16 (0x7d86#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[71]!)

private theorem runner_certificate_72 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 72 := by
  reseed_sail_decode16 (0x6165#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[72]!)

private theorem runner_certificate_73 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s 73 := by
  reseed_sail_decode16 (0x8082#16) in s under profile as aesInstruction
    agrees (decodeChunk runnerChunks[73]!)

private theorem node_certificate_39 (s : RegisterMachine)
    (profile : UserDecodeProfile s) :
    (ChunkImageDecodeAt aesInstruction decodeChunk nodeChunks) s 39 := by
  reseed_sail_decode32 (0x5b0030ef#32) in s under profile as aesInstruction
    agrees (decodeChunk nodeChunks[39]!)

theorem runner_user (s : RegisterMachine) (profile : UserDecodeProfile s) (i : Nat)
    (inside : i < runnerChunks.length) : (ChunkImageDecodeAt aesInstruction decodeChunk runnerChunks) s i := by
  rw [chunk_list_length.1] at inside
  interval_cases i
  · exact runner_certificate_0 s profile
  · exact runner_certificate_1 s profile
  · exact runner_certificate_2 s profile
  · exact runner_certificate_3 s profile
  · exact runner_certificate_4 s profile
  · exact runner_certificate_5 s profile
  · exact runner_certificate_6 s profile
  · exact runner_certificate_7 s profile
  · exact runner_certificate_8 s profile
  · exact runner_certificate_9 s profile
  · exact runner_certificate_10 s profile
  · exact runner_certificate_11 s profile
  · exact runner_certificate_12 s profile
  · exact runner_certificate_13 s profile
  · exact runner_certificate_14 s profile
  · exact runner_certificate_15 s profile
  · exact runner_certificate_16 s profile
  · exact runner_certificate_17 s profile
  · exact runner_certificate_18 s profile
  · exact runner_certificate_19 s profile
  · exact runner_certificate_20 s profile
  · exact runner_certificate_21 s profile
  · exact runner_certificate_22 s profile
  · exact runner_certificate_23 s profile
  · exact runner_certificate_24 s profile
  · exact runner_certificate_25 s profile
  · exact runner_certificate_26 s profile
  · exact runner_certificate_27 s profile
  · exact runner_certificate_28 s profile
  · exact runner_certificate_29 s profile
  · exact runner_certificate_30 s profile
  · exact runner_certificate_31 s profile
  · exact runner_certificate_32 s profile
  · exact runner_certificate_33 s profile
  · exact runner_certificate_34 s profile
  · exact runner_certificate_35 s profile
  · exact runner_certificate_36 s profile
  · exact runner_certificate_37 s profile
  · exact runner_certificate_38 s profile
  · exact runner_certificate_39 s profile
  · exact runner_certificate_40 s profile
  · exact runner_certificate_41 s profile
  · exact runner_certificate_42 s profile
  · exact runner_certificate_43 s profile
  · exact runner_certificate_44 s profile
  · exact runner_certificate_45 s profile
  · exact runner_certificate_46 s profile
  · exact runner_certificate_47 s profile
  · exact runner_certificate_48 s profile
  · exact runner_certificate_49 s profile
  · exact runner_certificate_50 s profile
  · exact runner_certificate_51 s profile
  · exact runner_certificate_52 s profile
  · exact runner_certificate_53 s profile
  · exact runner_certificate_54 s profile
  · exact runner_certificate_55 s profile
  · exact runner_certificate_56 s profile
  · exact runner_certificate_57 s profile
  · exact runner_certificate_58 s profile
  · exact runner_certificate_59 s profile
  · exact runner_certificate_60 s profile
  · exact runner_certificate_61 s profile
  · exact runner_certificate_62 s profile
  · exact runner_certificate_63 s profile
  · exact runner_certificate_64 s profile
  · exact runner_certificate_65 s profile
  · exact runner_certificate_66 s profile
  · exact runner_certificate_67 s profile
  · exact runner_certificate_68 s profile
  · exact runner_certificate_69 s profile
  · exact runner_certificate_70 s profile
  · exact runner_certificate_71 s profile
  · exact runner_certificate_72 s profile
  · exact runner_certificate_73 s profile

theorem node_user (s : RegisterMachine) (profile : UserDecodeProfile s) (i : Nat)
    (inside : i < nodeChunks.length) : (ChunkImageDecodeAt aesInstruction decodeChunk nodeChunks) s i := by
  by_cases same : i = 39
  · rw [same]
    exact node_certificate_39 s profile
  have agrees : runnerChunks[i]! = nodeChunks[i]! := by
    rw [chunk_list_length.2] at inside
    interval_cases i <;> first | rfl | contradiction
  have viaRunner := runner_user s profile i (by simpa only [chunk_list_length.1, chunk_list_length.2] using inside)
  unfold ChunkImageDecodeAt at viaRunner ⊢
  rw [agrees] at viaRunner
  exact viaRunner

end Discv5.SendWhoareyou.RISCV64
