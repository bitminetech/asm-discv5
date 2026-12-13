import ImportedProofs.Secp256k1Decompress.X86_64.AffineCall
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants execute_append move move_effect
  loadWord load_word_effect saveWord save_word_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.ARM64 (writeWords)

private theorem bswap_eq_reverse (w : Val) : Value.bswap .q w = Arm64.rev64 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Value.bswap, Value.byteRev, Value.trunc_q, Size.bytes, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Arm64.rev64]
  interval_cases i <;> simp (config := {decide := true})
  all_goals
    simp only [← BitVec.getLsbD_eq_getElem]
    repeat' first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_extractLsb']
    simp (config := {decide := true})

theorem bswap_step (s : Cpu) (live : s.ms = none) :
    step ⟨.bswap .q .rax, 3⟩ s =
      {s with regs := s.regs.set .rax (Arm64.rev64 (s.regs.get .rax)), rip := s.rip + 3#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, bswap_eq_reverse]

def loadCoordinate (src : Nat) (len : Nat) : List Instr :=
  [loadWord .r8 .rsp (BitVec.ofNat 64 src) len,
   loadWord .r9 .rsp (BitVec.ofNat 64 (src + 8)) len,
   loadWord .r10 .rsp (BitVec.ofNat 64 (src + 16)) len,
   loadWord .r11 .rsp (BitVec.ofNat 64 (src + 24)) len]

def publishWord (src : GPR) (dst : Nat) : List Instr :=
  [move .rax src, ⟨.bswap .q .rax, 3⟩, saveWord .rbp (BitVec.ofNat 64 dst) .rax 4]

def publishCoordinate (src dst loadLen : Nat) : List Instr :=
  loadCoordinate src loadLen ++ publishWord .r11 dst ++ publishWord .r10 (dst + 8) ++
    publishWord .r9 (dst + 16) ++ publishWord .r8 (dst + 24)

def succeed : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩

def publish : List Instr :=
  publishCoordinate 96 0 5 ++ publishCoordinate 128 32 8 ++ [succeed]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem publish_checked : checkPath 0x38 publish = true := by decide +kernel

theorem publish_replay {base : Val} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 0x38#64) (image : loaded instructions base s) (code : CodeAuthority instructions base a)
    (grants : DataGrants a publish s) (live : (execute publish s).ms = none) :
    LinkedReplay (family base) a s (parentTrace publish s) (execute publish s) :=
  path_replay publish_checked pc image code grants live

structure LoadedCoordinate (s t : Cpu) (src len : Nat) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 (4 * len)
  stack : t.regs.get .rsp = s.regs.get .rsp
  target : t.regs.get .rbp = s.regs.get .rbp
  high : t.regs.get .r11 = s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (src + 24))
  midHigh : t.regs.get .r10 = s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (src + 16))
  midLow : t.regs.get .r9 = s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (src + 8))
  low : t.regs.get .r8 = s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 src)
  memory : t.mem = s.mem
  live : t.ms = none

set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem load_coordinate_effect (s : Cpu) (src len : Nat) (live : s.ms = none) :
    LoadedCoordinate s (execute (loadCoordinate src len) s) src len := by
  constructor <;> simp (config := {decide := true}) [loadCoordinate, execute, load_word_effect,
    Regs.get_set_same, Regs.get_set_ne, live, ← BitVec.ofNat_add, BitVec.add_assoc]
  rw [show 4 * len = len + (len + (len + len)) by omega]
  congr 1
  omega

structure WroteWord (s t : Cpu) (src : GPR) (dst : Nat) : Prop where
  pc : t.rip = s.rip + 10#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 dst)
    (Arm64.rev64 (s.regs.get src))
  registers : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem publish_word_effect (s : Cpu) (src : GPR) (dst : Nat) (live : s.ms = none) :
    WroteWord s (execute (publishWord src dst) s) src dst := by
  have effect : execute (publishWord src dst) s = {s with
      regs := s.regs.set .rax (Arm64.rev64 (s.regs.get src))
      mem := s.mem.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 dst) (Arm64.rev64 (s.regs.get src))
      rip := s.rip + 10#64} := by
    simp (config := {decide := true}) [publishWord, execute, move_effect, bswap_step, save_word_effect,
      Regs.get_set_same, Regs.get_set_ne, live, BitVec.add_assoc]
  rw [effect]
  exact ⟨rfl, rfl, fun r apart => Regs.get_set_ne _ _ _ _ (Ne.symm apart), live⟩

def serializedWords (s : Cpu) (off : Nat) (i : Nat) : Val :=
  Arm64.rev64 (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 (off + 8 * (3 - i))))

structure PublishedCoordinate (s t : Cpu) (src dst len : Nat) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 (4 * len + 40)
  memory : byteView t.mem =
    writeWords (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 dst) (serializedWords s src) 4
  stack : t.regs.get .rsp = s.regs.get .rsp
  target : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem publish_coordinate_effect (s : Cpu) (src dst len : Nat) (live : s.ms = none) :
    PublishedCoordinate s (execute (publishCoordinate src dst len) s) src dst len := by
  let t := execute (loadCoordinate src len) s
  let a := execute (publishWord .r11 dst) t
  let b := execute (publishWord .r10 (dst + 8)) a
  let c := execute (publishWord .r9 (dst + 16)) b
  let d := execute (publishWord .r8 (dst + 24)) c
  have load := load_coordinate_effect s src len live
  have wa := publish_word_effect t .r11 dst load.live
  have wb := publish_word_effect a .r10 (dst + 8) wa.live
  have wc := publish_word_effect b .r9 (dst + 16) wb.live
  have wd := publish_word_effect c .r8 (dst + 24) wc.live
  have trace : execute (publishCoordinate src dst len) s = d := by
    simp only [publishCoordinate, execute_append, t, a, b, c, d]
  rw [trace]
  have kept (r : GPR) (other : r ≠ .rax) : d.regs.get r = t.regs.get r :=
    (wd.registers r other).trans ((wc.registers r other).trans ((wb.registers r other).trans (wa.registers r other)))
  refine ⟨?_, ?_, (kept .rsp (by decide)).trans load.stack,
    (kept .rbp (by decide)).trans load.target, wd.live⟩
  · rw [show d.rip = _ from wd.pc, show c.rip = _ from wc.pc, show b.rip = _ from wb.pc,
      show a.rip = _ from wa.pc, show t.rip = _ from load.pc,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  · rw [show d.mem = _ from wd.memory, show c.mem = _ from wc.memory, show b.mem = _ from wb.memory,
      show a.mem = _ from wa.memory, show t.mem = _ from load.memory]
    rw [show c.regs.get .rbp = _ from wc.registers _ (by decide),
      show b.regs.get .rbp = _ from wb.registers _ (by decide),
      show a.regs.get .rbp = _ from wa.registers _ (by decide), show t.regs.get .rbp = _ from load.target]
    rw [show c.regs.get .r8 = _ from wc.registers _ (by decide),
      show b.regs.get .r8 = _ from wb.registers _ (by decide),
      show a.regs.get .r8 = _ from wa.registers _ (by decide), show t.regs.get .r8 = _ from load.low]
    rw [show b.regs.get .r9 = _ from wb.registers _ (by decide),
      show a.regs.get .r9 = _ from wa.registers _ (by decide), show t.regs.get .r9 = _ from load.midLow,
      show a.regs.get .r10 = _ from wa.registers _ (by decide), show t.regs.get .r10 = _ from load.midHigh,
      show t.regs.get .r11 = _ from load.high]
    simp only [byteView_write64, writeWords, serializedWords, BitVec.ofNat_add, BitVec.add_assoc,
      Nat.reduceSub, Nat.reduceMul, Nat.add_zero, BitVec.add_zero]

end Discv5.Imported.Secp256k1Decompress.X86_64
