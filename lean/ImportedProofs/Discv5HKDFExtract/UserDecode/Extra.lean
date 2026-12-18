import ImportedProofs.Discv5HKDFExtract.UserDecode.Support
namespace Discv5.Imported.HKDFExtract.RISCV64.User
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open LeanRV64D
set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private theorem extra_entry_44 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 44 := by
  reseed_sail_decode16 (0x0109#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 44 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_48 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 48 := by
  reseed_sail_decode16 (0x0600#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 48 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_52 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 52 := by
  reseed_sail_decode16 (0x0e72#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 52 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_60 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 60 := by
  reseed_sail_decode16 (0x0c62#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 60 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_88 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 88 := by
  reseed_sail_decode16 (0x0109#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 88 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_100 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 100 := by
  reseed_sail_decode16 (0x00d8#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 100 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_104 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 104 := by
  reseed_sail_decode16 (0x8d9e#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 104 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_122 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 122 := by
  reseed_sail_decode16 (0x636e#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 122 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_126 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 126 := by
  reseed_sail_decode16 (0x0209#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 126 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_136 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 136 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 136 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_146 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 146 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 146 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_156 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 156 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 156 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_166 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 166 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 166 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_176 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 176 := by
  reseed_sail_decode16 (0x03fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 176 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_186 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 186 := by
  reseed_sail_decode16 (0x03fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 186 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_196 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 196 := by
  reseed_sail_decode16 (0x03fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 196 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_206 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 206 := by
  reseed_sail_decode16 (0x03fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 206 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_210 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 210 := by
  reseed_sail_decode16 (0x0089#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 210 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_216 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 216 := by
  reseed_sail_decode16 (0x0609#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 216 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_230 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 230 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 230 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_250 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 250 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 250 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_entry_262 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry s 262 := by
  reseed_sail_decode16 (0x0089#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.entry 262 Crypto.HMACSHA256.RISCV64.entry.image.size))

private theorem extra_key_50 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 50 := by
  reseed_sail_decode16 (0x0209#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 50 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_key_54 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 54 := by
  reseed_sail_decode16 (0x0209#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 54 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_key_58 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 58 := by
  reseed_sail_decode16 (0x0209#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 58 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_key_62 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 62 := by
  reseed_sail_decode16 (0x0209#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 62 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_key_66 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 66 := by
  reseed_sail_decode16 (0x0104#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 66 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_key_70 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 70 := by
  reseed_sail_decode16 (0x0400#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 70 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_key_74 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 74 := by
  reseed_sail_decode16 (0x0262#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 74 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_key_78 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 78 := by
  reseed_sail_decode16 (0x0084#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 78 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_key_96 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 96 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 96 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_key_116 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.key s 116 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.key 116 Crypto.HMACSHA256.RISCV64.key.image.size))

private theorem extra_finish_36 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 36 := by
  reseed_sail_decode32 (0x029389ef#32) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 36 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_40 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 40 := by
  reseed_sail_decode16 (0x0780#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 40 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_50 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 50 := by
  reseed_sail_decode16 (0x0600#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 50 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_56 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 56 := by
  reseed_sail_decode16 (0x0171#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 56 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_60 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 60 := by
  reseed_sail_decode16 (0x171e#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 60 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_66 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 66 := by
  reseed_sail_decode16 (0x717e#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 66 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_82 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 82 := by
  reseed_sail_decode16 (0x0181#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 82 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_94 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 94 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 94 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_98 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 98 := by
  reseed_sail_decode16 (0x0084#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 98 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_106 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 106 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 106 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_110 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 110 := by
  reseed_sail_decode16 (0x0104#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 110 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_118 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 118 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 118 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_122 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 122 := by
  reseed_sail_decode16 (0x0184#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 122 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_130 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 130 := by
  reseed_sail_decode16 (0x01fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 130 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_134 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 134 := by
  reseed_sail_decode16 (0x0204#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 134 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_142 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 142 := by
  reseed_sail_decode16 (0x03fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 142 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_146 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 146 := by
  reseed_sail_decode16 (0x0284#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 146 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_154 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 154 := by
  reseed_sail_decode16 (0x03fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 154 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_158 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 158 := by
  reseed_sail_decode16 (0x0304#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 158 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_166 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 166 := by
  reseed_sail_decode16 (0x03fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 166 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_170 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 170 := by
  reseed_sail_decode16 (0x0384#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 170 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem extra_finish_178 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish s 178 := by
  reseed_sail_decode16 (0x03fe#16) in s under profile as aesInstruction
    agrees (Option.map wrap (Crypto.HMACSHA256.RISCV64.decodeAtBound Crypto.HMACSHA256.RISCV64.finish 178 Crypto.HMACSHA256.RISCV64.finish.image.size))

private theorem certifyCons {P : Nat → Prop} {start : Nat} {rest : List Nat}
    (h : P start) (later : ∀ off ∈ rest, P off) : ∀ off ∈ start :: rest, P off := by
  intro off member
  rcases List.mem_cons.mp member with rfl | remaining
  · exact h
  · exact later off remaining

def entryExtraOffsets : List Nat := [44, 48, 52, 60, 88, 100, 104, 122, 126, 136, 146, 156, 166, 176, 186, 196, 206, 210, 216, 230, 250, 262]

theorem entryExtraDecode (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ∀ off ∈ entryExtraOffsets, ImageDecodeAt Crypto.HMACSHA256.RISCV64.entry m off := by
  unfold entryExtraOffsets
  apply certifyCons (extra_entry_44 m profile)
  apply certifyCons (extra_entry_48 m profile)
  apply certifyCons (extra_entry_52 m profile)
  apply certifyCons (extra_entry_60 m profile)
  apply certifyCons (extra_entry_88 m profile)
  apply certifyCons (extra_entry_100 m profile)
  apply certifyCons (extra_entry_104 m profile)
  apply certifyCons (extra_entry_122 m profile)
  apply certifyCons (extra_entry_126 m profile)
  apply certifyCons (extra_entry_136 m profile)
  apply certifyCons (extra_entry_146 m profile)
  apply certifyCons (extra_entry_156 m profile)
  apply certifyCons (extra_entry_166 m profile)
  apply certifyCons (extra_entry_176 m profile)
  apply certifyCons (extra_entry_186 m profile)
  apply certifyCons (extra_entry_196 m profile)
  apply certifyCons (extra_entry_206 m profile)
  apply certifyCons (extra_entry_210 m profile)
  apply certifyCons (extra_entry_216 m profile)
  apply certifyCons (extra_entry_230 m profile)
  apply certifyCons (extra_entry_250 m profile)
  apply certifyCons (extra_entry_262 m profile)
  simp

def keyExtraOffsets : List Nat := [50, 54, 58, 62, 66, 70, 74, 78, 96, 116]

theorem keyExtraDecode (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ∀ off ∈ keyExtraOffsets, ImageDecodeAt Crypto.HMACSHA256.RISCV64.key m off := by
  unfold keyExtraOffsets
  apply certifyCons (extra_key_50 m profile)
  apply certifyCons (extra_key_54 m profile)
  apply certifyCons (extra_key_58 m profile)
  apply certifyCons (extra_key_62 m profile)
  apply certifyCons (extra_key_66 m profile)
  apply certifyCons (extra_key_70 m profile)
  apply certifyCons (extra_key_74 m profile)
  apply certifyCons (extra_key_78 m profile)
  apply certifyCons (extra_key_96 m profile)
  apply certifyCons (extra_key_116 m profile)
  simp

def finishExtraOffsets : List Nat := [36, 40, 50, 56, 60, 66, 82, 94, 98, 106, 110, 118, 122, 130, 134, 142, 146, 154, 158, 166, 170, 178]

theorem finishExtraDecode (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ∀ off ∈ finishExtraOffsets, ImageDecodeAt Crypto.HMACSHA256.RISCV64.finish m off := by
  unfold finishExtraOffsets
  apply certifyCons (extra_finish_36 m profile)
  apply certifyCons (extra_finish_40 m profile)
  apply certifyCons (extra_finish_50 m profile)
  apply certifyCons (extra_finish_56 m profile)
  apply certifyCons (extra_finish_60 m profile)
  apply certifyCons (extra_finish_66 m profile)
  apply certifyCons (extra_finish_82 m profile)
  apply certifyCons (extra_finish_94 m profile)
  apply certifyCons (extra_finish_98 m profile)
  apply certifyCons (extra_finish_106 m profile)
  apply certifyCons (extra_finish_110 m profile)
  apply certifyCons (extra_finish_118 m profile)
  apply certifyCons (extra_finish_122 m profile)
  apply certifyCons (extra_finish_130 m profile)
  apply certifyCons (extra_finish_134 m profile)
  apply certifyCons (extra_finish_142 m profile)
  apply certifyCons (extra_finish_146 m profile)
  apply certifyCons (extra_finish_154 m profile)
  apply certifyCons (extra_finish_158 m profile)
  apply certifyCons (extra_finish_166 m profile)
  apply certifyCons (extra_finish_170 m profile)
  apply certifyCons (extra_finish_178 m profile)
  simp

end Discv5.Imported.HKDFExtract.RISCV64.User
