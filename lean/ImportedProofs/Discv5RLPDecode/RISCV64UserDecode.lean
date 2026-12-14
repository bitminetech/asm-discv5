-- Per-site Linux User certificates for the supplier decoder image.
import ImportedProofs.Discv5RLPDecode.RISCV64Expected
import ImportedProofs.Discv5ReseedRISCV64.UserDecode
import Models.RISCV64SailDecode

namespace Discv5.RLPDecode.RISCV64User

open Rlp.RISCV64
open Discv5.Reseed.RISCV64 (UserDecodeProfile)

open Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions

set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false

private theorem decodeRegister (word : BitVec 5) (s : RegisterMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem decodePause (s : RegisterMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decodeMulOperation (word : BitVec 3) (s : RegisterMachine) :
    (encdec_mul_op_backwards word).run s =
      if word = 0#3 then .ok ⟨.Low, .Signed, .Signed⟩ s
      else if word = 1#3 then .ok ⟨.High, .Signed, .Signed⟩ s
      else if word = 2#3 then .ok ⟨.High, .Signed, .Unsigned⟩ s
      else if word = 3#3 then .ok ⟨.High, .Unsigned, .Unsigned⟩ s
      else .error (.Assertion "Pattern match failure at unknown location") s := by
  obtain ⟨⟨n, hn⟩⟩ := word
  interval_cases n <;> rfl

macro "rlp_user_decode32 " word:term:max " in " s:term:max " under " profile:term:max
    " agrees " legacy:term : tactic =>
  `(tactic|
    (change ∃ (bytes : Nat) (ast : LeanRV64D.instruction) (op : Op),
      some (4, (encdec_backwards $word).run $s) =
        some (bytes, .ok ast $s) ∧
      userProjection (bytes, ast) = some op ∧ $legacy = some op
     unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, decodeMulOperation,
       decodePause, ($profile).landing, run_currentlyEnabled_mul $s ($profile).misa,
       run_currentlyEnabled_zmmul $s ($profile).misa, if_false, if_true]
     refine ⟨_, _, _, rfl, rfl, ?_⟩
     first | rfl | decide +kernel))

private theorem agreeCons {P : Nat → Prop} {n : Nat} {ns : List Nat}
    (first : P n) (rest : ∀ i ∈ ns, P i) : ∀ i ∈ n :: ns, P i := by
  intro i member
  rcases List.mem_cons.mp member with rfl | later
  · exact first
  · exact rest i later

private theorem decoded_0 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 0 := by
  reseed_sail_decode16 (0x6510#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[0]!)

private theorem decoded_1 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 1 := by
  reseed_sail_decode16 (0x962a#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[1]!)

private theorem decoded_2 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 2 := by
  reseed_sail_decode32 (0x1053283#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[2]!)

private theorem decoded_3 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 3 := by
  reseed_sail_decode32 (0x1a028763#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[3]!)

private theorem decoded_4 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 4 := by
  reseed_sail_decode32 (0x1858713#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[4]!)

private theorem decoded_5 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 5 := by
  reseed_sail_decode32 (0x5bf03#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[5]!)

private theorem decoded_6 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 6 := by
  reseed_sail_decode16 (0x4ee1#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[6]!)

private theorem decoded_7 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 7 := by
  reseed_sail_decode16 (0x4781#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[7]!)

private theorem decoded_8 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 8 := by
  reseed_sail_decode32 (0x1df6663#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[8]!)

private theorem decoded_9 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 9 := by
  rlp_user_decode32 (0x41df0f33#32) in s under profile
    agrees (decodeChunk decodeInstructions[9]!)

private theorem decoded_10 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 10 := by
  reseed_sail_decode32 (0x5f5793#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[10]!)

private theorem decoded_11 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 11 := by
  reseed_sail_decode16 (0x4801#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[11]!)

private theorem decoded_12 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 12 := by
  reseed_sail_decode16 (0x4881#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[12]!)

private theorem decoded_13 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 13 := by
  reseed_sail_decode16 (0x537d#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[13]!)

private theorem decoded_14 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 14 := by
  reseed_sail_decode16 (0x4385#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[14]!)

private theorem decoded_15 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 15 := by
  rlp_user_decode32 (0x41128e33#32) in s under profile
    agrees (decodeChunk decodeInstructions[15]!)

private theorem decoded_16 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 16 := by
  reseed_sail_decode32 (0x1160eb3#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[16]!)

private theorem decoded_17 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 17 := by
  reseed_sail_decode32 (0xece83#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[17]!)

private theorem decoded_18 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 18 := by
  reseed_sail_decode32 (0x8000f13#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[18]!)

private theorem decoded_19 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 19 := by
  reseed_sail_decode32 (0x1eefc63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[19]!)

private theorem decoded_20 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 20 := by
  reseed_sail_decode32 (0x38563#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[20]!)

private theorem decoded_21 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 21 := by
  reseed_sail_decode16 (0x4f05#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[21]!)

private theorem decoded_22 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 22 := by
  reseed_sail_decode32 (0x19ee1063#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[22]!)

private theorem decoded_23 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 23 := by
  reseed_sail_decode16 (0x4f05#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[23]!)

private theorem decoded_24 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 24 := by
  reseed_sail_decode16 (0x86c6#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[24]!)

private theorem decoded_25 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 25 := by
  reseed_sail_decode32 (0x188513#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[25]!)

private theorem decoded_26 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 26 := by
  reseed_sail_decode16 (0xa8d1#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[26]!)

private theorem decoded_27 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 27 := by
  reseed_sail_decode32 (0xb700f13#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[27]!)

private theorem decoded_28 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 28 := by
  reseed_sail_decode32 (0x3df6c63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[28]!)

private theorem decoded_29 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 29 := by
  reseed_sail_decode32 (0xf80e8f13#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[29]!)

private theorem decoded_30 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 30 := by
  reseed_sail_decode32 (0x15cf7f63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[30]!)

private theorem decoded_31 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 31 := by
  reseed_sail_decode32 (0x38663#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[31]!)

private theorem decoded_32 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 32 := by
  reseed_sail_decode32 (0x1f0f93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[32]!)

private theorem decoded_33 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 33 := by
  reseed_sail_decode32 (0x15cfeb63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[33]!)

private theorem decoded_34 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 34 := by
  reseed_sail_decode16 (0x4f85#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[34]!)

private theorem decoded_35 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 35 := by
  reseed_sail_decode32 (0x1ff1a63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[35]!)

private theorem decoded_36 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 36 := by
  reseed_sail_decode32 (0x1160fb3#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[36]!)

private theorem decoded_37 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 37 := by
  reseed_sail_decode32 (0x1fcf83#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[37]!)

private theorem decoded_38 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 38 := by
  reseed_sail_decode32 (0x8000693#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[38]!)

private theorem decoded_39 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 39 := by
  reseed_sail_decode32 (0x14dfe463#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[39]!)

private theorem decoded_40 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 40 := by
  reseed_sail_decode32 (0x188693#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[40]!)

private theorem decoded_41 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 41 := by
  reseed_sail_decode32 (0x1e68533#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[41]!)

private theorem decoded_42 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 42 := by
  reseed_sail_decode16 (0xa861#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[42]!)

private theorem decoded_43 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 43 := by
  reseed_sail_decode32 (0xbf00f13#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[43]!)

private theorem decoded_44 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 44 := by
  reseed_sail_decode32 (0x1df6663#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[44]!)

private theorem decoded_45 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 45 := by
  reseed_sail_decode32 (0xf49e8f93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[45]!)

private theorem decoded_46 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 46 := by
  reseed_sail_decode16 (0x4585#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[46]!)

private theorem decoded_47 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 47 := by
  reseed_sail_decode16 (0xa02d#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[47]!)

private theorem decoded_48 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 48 := by
  reseed_sail_decode32 (0xf700f13#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[48]!)

private theorem decoded_49 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 49 := by
  reseed_sail_decode32 (0x1df6f63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[49]!)

private theorem decoded_50 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 50 := by
  reseed_sail_decode32 (0xf40e8f13#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[50]!)

private theorem decoded_51 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 51 := by
  reseed_sail_decode32 (0x11cf7963#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[51]!)

private theorem decoded_52 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 52 := by
  reseed_sail_decode32 (0x38663#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[52]!)

private theorem decoded_53 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 53 := by
  reseed_sail_decode32 (0x1f0f93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[53]!)

private theorem decoded_54 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 54 := by
  reseed_sail_decode32 (0x11cfe563#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[54]!)

private theorem decoded_55 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 55 := by
  reseed_sail_decode32 (0x188693#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[55]!)

private theorem decoded_56 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 56 := by
  reseed_sail_decode16 (0xa069#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[56]!)

private theorem decoded_57 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 57 := by
  reseed_sail_decode32 (0xf09e8f93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[57]!)

private theorem decoded_58 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 58 := by
  reseed_sail_decode16 (0x4589#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[58]!)

private theorem decoded_59 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 59 := by
  reseed_sail_decode32 (0xfcffb63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[59]!)

private theorem decoded_60 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 60 := by
  reseed_sail_decode32 (0x1160533#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[60]!)

private theorem decoded_61 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 61 := by
  reseed_sail_decode16 (0x505#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[61]!)

private theorem decoded_62 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 62 := by
  reseed_sail_decode32 (0x54f03#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[62]!)

private theorem decoded_63 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 63 := by
  reseed_sail_decode32 (0xe0f0a63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[63]!)

private theorem decoded_64 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 64 := by
  reseed_sail_decode32 (0x1f50eb3#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[64]!)

private theorem decoded_65 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 65 := by
  reseed_sail_decode16 (0x4f01#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[65]!)

private theorem decoded_66 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 66 := by
  reseed_sail_decode16 (0xf22#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[66]!)

private theorem decoded_67 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 67 := by
  reseed_sail_decode32 (0x54683#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[67]!)

private theorem decoded_68 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 68 := by
  reseed_sail_decode32 (0xdf6f33#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[68]!)

private theorem decoded_69 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 69 := by
  reseed_sail_decode16 (0x505#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[69]!)

private theorem decoded_70 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 70 := by
  reseed_sail_decode32 (0xffd51ae3#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[70]!)

private theorem decoded_71 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 71 := by
  reseed_sail_decode32 (0x1f886b3#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[71]!)

private theorem decoded_72 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 72 := by
  reseed_sail_decode16 (0x685#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[72]!)

private theorem decoded_73 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 73 := by
  reseed_sail_decode32 (0x38663#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[73]!)

private theorem decoded_74 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 74 := by
  reseed_sail_decode32 (0x3800e93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[74]!)

private theorem decoded_75 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 75 := by
  reseed_sail_decode32 (0xddf6663#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[75]!)

private theorem decoded_76 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 76 := by
  rlp_user_decode32 (0x41fe0533#32) in s under profile
    agrees (decodeChunk decodeInstructions[76]!)

private theorem decoded_77 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 77 := by
  reseed_sail_decode16 (0x157d#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[77]!)

private theorem decoded_78 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 78 := by
  reseed_sail_decode32 (0xbe56b63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[78]!)

private theorem decoded_79 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 79 := by
  reseed_sail_decode32 (0xaf0463#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[79]!)

private theorem decoded_80 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 80 := by
  reseed_sail_decode32 (0xa039963#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[80]!)

private theorem decoded_81 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 81 := by
  reseed_sail_decode32 (0x3800e93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[81]!)

private theorem decoded_82 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 82 := by
  reseed_sail_decode32 (0xbdf6963#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[82]!)

private theorem decoded_83 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 83 := by
  reseed_sail_decode16 (0x4e89#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[83]!)

private theorem decoded_84 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 84 := by
  reseed_sail_decode32 (0x3d58663#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[84]!)

private theorem decoded_85 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 85 := by
  reseed_sail_decode32 (0x1e68533#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[85]!)

private theorem decoded_86 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 86 := by
  reseed_sail_decode32 (0x8f87a63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[86]!)

private theorem decoded_87 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 87 := by
  reseed_sail_decode32 (0x581e93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[87]!)

private theorem decoded_88 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 88 := by
  reseed_sail_decode16 (0x9eba#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[88]!)

private theorem decoded_89 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 89 := by
  reseed_sail_decode16 (0x4f85#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[89]!)

private theorem decoded_90 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 90 := by
  reseed_sail_decode32 (0x1feb023#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[90]!)

private theorem decoded_91 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 91 := by
  reseed_sail_decode32 (0xdeb423#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[91]!)

private theorem decoded_92 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 92 := by
  reseed_sail_decode32 (0x1eeb823#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[92]!)

private theorem decoded_93 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 93 := by
  reseed_sail_decode16 (0x4f85#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[93]!)

private theorem decoded_94 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 94 := by
  reseed_sail_decode32 (0x1febc23#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[94]!)

private theorem decoded_95 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 95 := by
  reseed_sail_decode16 (0x805#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[95]!)

private theorem decoded_96 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 96 := by
  reseed_sail_decode16 (0x88aa#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[96]!)

private theorem decoded_97 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 97 := by
  reseed_sail_decode16 (0xa025#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[97]!)

private theorem decoded_98 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 98 := by
  reseed_sail_decode32 (0x6f87863#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[98]!)

private theorem decoded_99 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 99 := by
  reseed_sail_decode32 (0x581e93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[99]!)

private theorem decoded_100 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 100 := by
  reseed_sail_decode16 (0x9eba#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[100]!)

private theorem decoded_101 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 101 := by
  reseed_sail_decode16 (0x4f89#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[101]!)

private theorem decoded_102 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 102 := by
  reseed_sail_decode32 (0x1feb023#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[102]!)

private theorem decoded_103 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 103 := by
  reseed_sail_decode32 (0xdeb423#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[103]!)

private theorem decoded_104 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 104 := by
  reseed_sail_decode32 (0x1eeb823#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[104]!)

private theorem decoded_105 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 105 := by
  reseed_sail_decode32 (0x6ebc23#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[105]!)

private theorem decoded_106 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 106 := by
  reseed_sail_decode16 (0x8342#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[106]!)

private theorem decoded_107 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 107 := by
  reseed_sail_decode16 (0x805#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[107]!)

private theorem decoded_108 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 108 := by
  reseed_sail_decode16 (0x88b6#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[108]!)

private theorem decoded_109 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 109 := by
  reseed_sail_decode32 (0x1e682b3#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[109]!)

private theorem decoded_110 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 110 := by
  reseed_sail_decode16 (0x4381#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[110]!)

private theorem decoded_111 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 111 := by
  reseed_sail_decode32 (0xea589de3#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[111]!)

private theorem decoded_112 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 112 := by
  reseed_sail_decode16 (0x5efd#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[112]!)

private theorem decoded_113 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 113 := by
  reseed_sail_decode32 (0x3d30863#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[113]!)

private theorem decoded_114 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 114 := by
  reseed_sail_decode32 (0x531e93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[114]!)

private theorem decoded_115 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 115 := by
  reseed_sail_decode16 (0x9eba#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[115]!)

private theorem decoded_116 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 116 := by
  reseed_sail_decode32 (0x18ebf83#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[116]!)

private theorem decoded_117 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 117 := by
  rlp_user_decode32 (0x40680f33#32) in s under profile
    agrees (decodeChunk decodeInstructions[117]!)

private theorem decoded_118 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 118 := by
  reseed_sail_decode32 (0x1eebc23#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[118]!)

private theorem decoded_119 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 119 := by
  reseed_sail_decode16 (0x837e#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[119]!)

private theorem decoded_120 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 120 := by
  reseed_sail_decode16 (0x5efd#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[120]!)

private theorem decoded_121 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 121 := by
  reseed_sail_decode32 (0x1d30b63#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[121]!)

private theorem decoded_122 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 122 := by
  reseed_sail_decode32 (0x531e93#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[122]!)

private theorem decoded_123 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 123 := by
  reseed_sail_decode16 (0x9eba#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[123]!)

private theorem decoded_124 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 124 := by
  reseed_sail_decode32 (0x8eb283#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[124]!)

private theorem decoded_125 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 125 := by
  reseed_sail_decode32 (0x10ebf03#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[125]!)

private theorem decoded_126 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 126 := by
  reseed_sail_decode16 (0x92fa#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[126]!)

private theorem decoded_127 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 127 := by
  reseed_sail_decode16 (0xb7f1#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[127]!)

private theorem decoded_128 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 128 := by
  reseed_sail_decode16 (0x4ee1#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[128]!)

private theorem decoded_129 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 129 := by
  reseed_sail_decode32 (0xffd73823#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[129]!)

private theorem decoded_130 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 130 := by
  reseed_sail_decode32 (0xff073c23#32) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[130]!)

private theorem decoded_131 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 131 := by
  reseed_sail_decode16 (0x4501#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[131]!)

private theorem decoded_132 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 132 := by
  reseed_sail_decode16 (0x8082#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[132]!)

private theorem decoded_133 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 133 := by
  reseed_sail_decode16 (0x4509#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[133]!)

private theorem decoded_134 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 134 := by
  reseed_sail_decode16 (0x8082#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[134]!)

private theorem decoded_135 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 135 := by
  reseed_sail_decode16 (0x4505#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[135]!)

private theorem decoded_136 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 136 := by
  reseed_sail_decode16 (0x8082#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[136]!)

private theorem decoded_137 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 137 := by
  reseed_sail_decode16 (0x450d#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[137]!)

private theorem decoded_138 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 138 := by
  reseed_sail_decode16 (0x8082#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[138]!)

private theorem decoded_139 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 139 := by
  reseed_sail_decode16 (0x4511#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[139]!)

private theorem decoded_140 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 140 := by
  reseed_sail_decode16 (0x8082#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[140]!)

private theorem decoded_141 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 141 := by
  reseed_sail_decode16 (0x4515#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[141]!)

private theorem decoded_142 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 142 := by
  reseed_sail_decode16 (0x8082#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[142]!)

private theorem decoded_143 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 143 := by
  reseed_sail_decode16 (0x4519#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[143]!)

private theorem decoded_144 (s : RegisterMachine) (profile : UserDecodeProfile s) :
    ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s 144 := by
  reseed_sail_decode16 (0x8082#16) in s under profile as userProjection
    agrees (decodeChunk decodeInstructions[144]!)

private def starts : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144]

private theorem starts_complete :
    List.range decodeInstructions.length = starts := by decide +kernel

theorem userCertificate (s : RegisterMachine) (profile : UserDecodeProfile s) (i : Nat)
    (bound : i < decodeInstructions.length) : ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s i := by
  have all : ∀ k ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144], ChunkImageDecodeAt userProjection decodeChunk decodeInstructions s k := by
    apply agreeCons (decoded_0 s profile)
    apply agreeCons (decoded_1 s profile)
    apply agreeCons (decoded_2 s profile)
    apply agreeCons (decoded_3 s profile)
    apply agreeCons (decoded_4 s profile)
    apply agreeCons (decoded_5 s profile)
    apply agreeCons (decoded_6 s profile)
    apply agreeCons (decoded_7 s profile)
    apply agreeCons (decoded_8 s profile)
    apply agreeCons (decoded_9 s profile)
    apply agreeCons (decoded_10 s profile)
    apply agreeCons (decoded_11 s profile)
    apply agreeCons (decoded_12 s profile)
    apply agreeCons (decoded_13 s profile)
    apply agreeCons (decoded_14 s profile)
    apply agreeCons (decoded_15 s profile)
    apply agreeCons (decoded_16 s profile)
    apply agreeCons (decoded_17 s profile)
    apply agreeCons (decoded_18 s profile)
    apply agreeCons (decoded_19 s profile)
    apply agreeCons (decoded_20 s profile)
    apply agreeCons (decoded_21 s profile)
    apply agreeCons (decoded_22 s profile)
    apply agreeCons (decoded_23 s profile)
    apply agreeCons (decoded_24 s profile)
    apply agreeCons (decoded_25 s profile)
    apply agreeCons (decoded_26 s profile)
    apply agreeCons (decoded_27 s profile)
    apply agreeCons (decoded_28 s profile)
    apply agreeCons (decoded_29 s profile)
    apply agreeCons (decoded_30 s profile)
    apply agreeCons (decoded_31 s profile)
    apply agreeCons (decoded_32 s profile)
    apply agreeCons (decoded_33 s profile)
    apply agreeCons (decoded_34 s profile)
    apply agreeCons (decoded_35 s profile)
    apply agreeCons (decoded_36 s profile)
    apply agreeCons (decoded_37 s profile)
    apply agreeCons (decoded_38 s profile)
    apply agreeCons (decoded_39 s profile)
    apply agreeCons (decoded_40 s profile)
    apply agreeCons (decoded_41 s profile)
    apply agreeCons (decoded_42 s profile)
    apply agreeCons (decoded_43 s profile)
    apply agreeCons (decoded_44 s profile)
    apply agreeCons (decoded_45 s profile)
    apply agreeCons (decoded_46 s profile)
    apply agreeCons (decoded_47 s profile)
    apply agreeCons (decoded_48 s profile)
    apply agreeCons (decoded_49 s profile)
    apply agreeCons (decoded_50 s profile)
    apply agreeCons (decoded_51 s profile)
    apply agreeCons (decoded_52 s profile)
    apply agreeCons (decoded_53 s profile)
    apply agreeCons (decoded_54 s profile)
    apply agreeCons (decoded_55 s profile)
    apply agreeCons (decoded_56 s profile)
    apply agreeCons (decoded_57 s profile)
    apply agreeCons (decoded_58 s profile)
    apply agreeCons (decoded_59 s profile)
    apply agreeCons (decoded_60 s profile)
    apply agreeCons (decoded_61 s profile)
    apply agreeCons (decoded_62 s profile)
    apply agreeCons (decoded_63 s profile)
    apply agreeCons (decoded_64 s profile)
    apply agreeCons (decoded_65 s profile)
    apply agreeCons (decoded_66 s profile)
    apply agreeCons (decoded_67 s profile)
    apply agreeCons (decoded_68 s profile)
    apply agreeCons (decoded_69 s profile)
    apply agreeCons (decoded_70 s profile)
    apply agreeCons (decoded_71 s profile)
    apply agreeCons (decoded_72 s profile)
    apply agreeCons (decoded_73 s profile)
    apply agreeCons (decoded_74 s profile)
    apply agreeCons (decoded_75 s profile)
    apply agreeCons (decoded_76 s profile)
    apply agreeCons (decoded_77 s profile)
    apply agreeCons (decoded_78 s profile)
    apply agreeCons (decoded_79 s profile)
    apply agreeCons (decoded_80 s profile)
    apply agreeCons (decoded_81 s profile)
    apply agreeCons (decoded_82 s profile)
    apply agreeCons (decoded_83 s profile)
    apply agreeCons (decoded_84 s profile)
    apply agreeCons (decoded_85 s profile)
    apply agreeCons (decoded_86 s profile)
    apply agreeCons (decoded_87 s profile)
    apply agreeCons (decoded_88 s profile)
    apply agreeCons (decoded_89 s profile)
    apply agreeCons (decoded_90 s profile)
    apply agreeCons (decoded_91 s profile)
    apply agreeCons (decoded_92 s profile)
    apply agreeCons (decoded_93 s profile)
    apply agreeCons (decoded_94 s profile)
    apply agreeCons (decoded_95 s profile)
    apply agreeCons (decoded_96 s profile)
    apply agreeCons (decoded_97 s profile)
    apply agreeCons (decoded_98 s profile)
    apply agreeCons (decoded_99 s profile)
    apply agreeCons (decoded_100 s profile)
    apply agreeCons (decoded_101 s profile)
    apply agreeCons (decoded_102 s profile)
    apply agreeCons (decoded_103 s profile)
    apply agreeCons (decoded_104 s profile)
    apply agreeCons (decoded_105 s profile)
    apply agreeCons (decoded_106 s profile)
    apply agreeCons (decoded_107 s profile)
    apply agreeCons (decoded_108 s profile)
    apply agreeCons (decoded_109 s profile)
    apply agreeCons (decoded_110 s profile)
    apply agreeCons (decoded_111 s profile)
    apply agreeCons (decoded_112 s profile)
    apply agreeCons (decoded_113 s profile)
    apply agreeCons (decoded_114 s profile)
    apply agreeCons (decoded_115 s profile)
    apply agreeCons (decoded_116 s profile)
    apply agreeCons (decoded_117 s profile)
    apply agreeCons (decoded_118 s profile)
    apply agreeCons (decoded_119 s profile)
    apply agreeCons (decoded_120 s profile)
    apply agreeCons (decoded_121 s profile)
    apply agreeCons (decoded_122 s profile)
    apply agreeCons (decoded_123 s profile)
    apply agreeCons (decoded_124 s profile)
    apply agreeCons (decoded_125 s profile)
    apply agreeCons (decoded_126 s profile)
    apply agreeCons (decoded_127 s profile)
    apply agreeCons (decoded_128 s profile)
    apply agreeCons (decoded_129 s profile)
    apply agreeCons (decoded_130 s profile)
    apply agreeCons (decoded_131 s profile)
    apply agreeCons (decoded_132 s profile)
    apply agreeCons (decoded_133 s profile)
    apply agreeCons (decoded_134 s profile)
    apply agreeCons (decoded_135 s profile)
    apply agreeCons (decoded_136 s profile)
    apply agreeCons (decoded_137 s profile)
    apply agreeCons (decoded_138 s profile)
    apply agreeCons (decoded_139 s profile)
    apply agreeCons (decoded_140 s profile)
    apply agreeCons (decoded_141 s profile)
    apply agreeCons (decoded_142 s profile)
    apply agreeCons (decoded_143 s profile)
    apply agreeCons (decoded_144 s profile)
    intro k absent
    cases absent
  have member : i ∈ starts := by
    rw [← starts_complete]
    exact List.mem_range.mpr bound
  exact all i member

end Discv5.RLPDecode.RISCV64User
