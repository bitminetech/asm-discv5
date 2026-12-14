import Models.Discv5ENRDecodeARM64Image
import Proofs.ARM64.ImportedFetchBinding

namespace Discv5.ENRDecode.ARM64.Image

open Arm64

private theorem readWord (base : BitVec 64) (ws : List (BitVec 32)) (i : Nat) :
    (Program.ofWords base ws [] noSyscalls).readWordOff (4 * i) = ws[i]? := by
  induction ws generalizing i with
  | nil => simp [Program.ofWords, Program.readWordOff]
  | cons w tail ih =>
    cases i with
    | zero =>
      simp [Program.ofWords, Program.readWordOff, Program.wordToBytesLE]
      bv_normalize
    | succ i =>
      have alg : 4 * (i + 1) = 4 + 4 * i := by omega
      simp only [alg, List.getElem?_cons_succ]
      simp [Program.readWordOff, Program.ofWords, Program.wordToBytesLE] at ih ⊢
      simpa [show 4 + 4 * i = (4 * i).succ.succ.succ.succ by omega] using ih i

def instruction (base : BitVec 64) (target : Callee → BitVec 64) (i : Nat) : Option Instr :=
  ((words base target)[i]?).bind decode

theorem fixedInstruction {base : BitVec 64} {target : Callee → BitVec 64} {i : Nat}
    (noCall : callSites.lookup (4 * i) = none) :
    instruction base target i = fixedWords[i]?.bind decode := by
  simp [instruction, words, List.getElem?_mapIdx, noCall]

theorem noHooks (base address : BitVec 64) (target : Callee → BitVec 64) :
    (program base target).externAt? address = none := by
  simp [program, Program.ofWords, Program.externAt?, Program.hookAtOff?]

theorem fetchLoaded {base : BitVec 64} {target : Callee → BitVec 64} {i : Nat}
    {s : State} {op : Instr} (bound : 4 * i < 2^64)
    (image : instruction base target i = some op) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (loaded : (program base target).CodeLoaded s.mem) :
    (program base target).fetchMem s.mem s.pc = some op := by
  apply Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded
  rw [pc, Program.fetch, noHooks]
  change (((program base target).readWordOff ((base + BitVec.ofNat 64 (4 * i) - base).toNat)).bind decode) = _
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  unfold program
  rw [readWord]
  exact image

theorem stepLoaded {base : BitVec 64} {target : Callee → BitVec 64} {i : Nat}
    {s : State} {op : Instr} (bound : 4 * i < 2^64)
    (image : instruction base target i = some op) (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (loaded : (program base target).CodeLoaded s.mem) (live : s.status = .Running) :
    Step (program base target) s ((program base target).evalInst op s) :=
  .exec live (fetchLoaded bound image pc loaded)

private theorem decodeBranchLink (word : BitVec 26) :
    decode (0x94000000#32 ||| word.zeroExtend 32) = some (.bl (word.signExtend 64 <<< 2)) := by
  let w : BitVec 32 := 0x94000000#32 ||| word.zeroExtend 32
  have m0 : (w == 0xd503201f#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 30) equal
    simp [w, BitVec.zeroExtend] at bit
  have m1 : ((w &&& 0xffe0001f#32) == 0xd4000001#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 30) equal
    simp [w, BitVec.zeroExtend] at bit
  have m2 : ((w &&& 0xffe0001f#32) == 0xd4200000#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 30) equal
    simp [w, BitVec.zeroExtend] at bit
  have m3 : ((w &&& 0xfffff01f#32) == 0xd503201f#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 30) equal
    simp [w, BitVec.zeroExtend] at bit
  have m4 : ((w &&& 0xffff0000#32) == 0#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 31) equal
    simp [w, BitVec.zeroExtend] at bit
  have m5 : ((w &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 30) equal
    simp [w, BitVec.zeroExtend] at bit
  have m6 : ((w &&& 0x1f000000#32) == 0x10000000#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 26) equal
    simp [w, BitVec.zeroExtend] at bit
  have m7 : ((w &&& 0x1f800000#32) == 0x11000000#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 26) equal
    simp [w, BitVec.zeroExtend] at bit
  have m8 : ((w &&& 0x1f800000#32) == 0x12000000#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 26) equal
    simp [w, BitVec.zeroExtend] at bit
  have m9 : ((w &&& 0x1f800000#32) == 0x12800000#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 26) equal
    simp [w, BitVec.zeroExtend] at bit
  have m10 : ((w &&& 0x1f800000#32) == 0x13000000#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 26) equal
    simp [w, BitVec.zeroExtend] at bit
  have m11 : ((w &&& 0x7f800000#32) == 0x13800000#32) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro equal
    have bit := congrArg (fun x : BitVec 32 => x.getLsbD 26) equal
    simp [w, BitVec.zeroExtend] at bit
  have m12 : ((w &&& 0x7c000000#32) == 0x14000000#32) = true := by
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp [w, BitVec.zeroExtend]
  have link : w.getLsbD 31 = true := by
    simp [w, BitVec.zeroExtend]
  have immediate : w.extractLsb' 0 26 = word := by
    exact BitVec.eq_of_getLsbD_eq (by intro i hi; interval_cases i <;> simp [w, BitVec.zeroExtend])
  change decode w = _
  unfold decode
  simp only [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, link, immediate, Bool.false_and, Bool.false_eq_true, if_false, if_true]

theorem linkedInstruction {base : BitVec 64} {target : Callee → BitVec 64}
    {i : Nat} {callee : Callee} {imm : BitVec 26}
    (site : callSites.lookup (4 * i) = some callee) (inside : i < fixedWords.length)
    (disp : target callee - (base + BitVec.ofNat 64 (4 * i)) = imm.signExtend 64 <<< 2) :
    instruction base target i = some (.bl (imm.signExtend 64 <<< 2)) := by
  have mask : ((((imm.signExtend 64 <<< 2) >>> 2).truncate 32) &&& 0x03ffffff) =
      imm.zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem, BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_signExtend]
  simp only [instruction, words, List.getElem?_mapIdx, List.getElem?_eq_getElem inside,
    Option.map_some, Option.bind_some, site, branchLinkWord, disp]
  rw [mask]
  exact decodeBranchLink imm

theorem stepLinked {base : BitVec 64} {target : Callee → BitVec 64} {i : Nat}
    {s : State} {callee : Callee} {imm : BitVec 26}
    (bound : 4 * i < 2^64) (site : callSites.lookup (4 * i) = some callee)
    (inside : i < fixedWords.length)
    (disp : target callee - (base + BitVec.ofNat 64 (4 * i)) = imm.signExtend 64 <<< 2)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (loaded : (program base target).CodeLoaded s.mem) (live : s.status = .Running) :
    Step (program base target) s ((s.writeReg64 .lr (s.pc + 4)).setPC (target callee)) := by
  have step := stepLoaded bound (linkedInstruction site inside disp) pc loaded live
  have landing : s.pc + (imm.signExtend 64 <<< 2) = target callee := by
    rw [← disp, ← pc, BitVec.add_comm, BitVec.sub_add_cancel]
  simpa [Program.evalInst, execInstWithSvc, landing] using step

theorem appendSteps {p : Program} {s a t : State}
    (left : Steps p s a) (right : Steps p a t) : Steps p s t := by
  induction left with
  | refl => exact right
  | step first _ ih => exact .step first (ih right)

end Discv5.ENRDecode.ARM64.Image
