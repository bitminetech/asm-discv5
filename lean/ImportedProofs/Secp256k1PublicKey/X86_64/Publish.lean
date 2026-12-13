import ImportedProofs.Secp256k1PublicKey.X86_64.Arguments
import ImportedProofs.Secp256k1PublicKey.X86_64.Front
import Proofs.P256ModPow.X86CopyAccess

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)

private def readRSP (dst : GPR) (off : Val) : Instr :=
  ⟨.mov .q (.reg dst) (.mem (fromReg .rsp off)), 8⟩

private def tag : List Instr :=
  [readRSP .rax 256, ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩,
   ⟨.bin .or .d (.reg .rax) (.imm 2), 3⟩, ⟨.mov .b (.mem (fromReg .rbp 0)) (.reg .rax), 3⟩]

private def storeBE (r : GPR) (off : Val) : List Instr :=
  [⟨.mov .q (.reg .rax) (.reg r), 3⟩, ⟨.bswap .q .rax, 3⟩,
   ⟨.mov .q (.mem (fromReg .rbp off)) (.reg .rax), 4⟩]

private def emit : List Instr :=
  tag ++ [readRSP .r8 224, readRSP .r9 232, readRSP .r10 240, readRSP .r11 248] ++
    storeBE .r11 1 ++ storeBE .r10 9 ++ storeBE .r9 17 ++ storeBE .r8 25 ++
    [⟨.mov .d (.reg .rax) (.imm 0), 5⟩]

theorem publish_code : publish = emit := by decide +kernel

def tagValue (s : Cpu) : Val := ((s.mem.readSize .q (s.regs.get .rsp + 256#64)) &&& 1#64) ||| 2#64

def taggedMemory (s : Cpu) : Mem := s.mem.writeSize .b (s.regs.get .rbp) (tagValue s)

def reversedLimb (s : Cpu) (off : Val) : Val :=
  Arm64.rev64 ((taggedMemory s).readSize .q (s.regs.get .rsp + off))

def publishedMemory (s : Cpu) : Mem :=
  (((((taggedMemory s).writeSize .q (s.regs.get .rbp + 1#64) (reversedLimb s 248)).writeSize .q
     (s.regs.get .rbp + 9#64) (reversedLimb s 240)).writeSize .q
     (s.regs.get .rbp + 17#64) (reversedLimb s 232)).writeSize .q
     (s.regs.get .rbp + 25#64) (reversedLimb s 224))

structure Published (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 94#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  status : t.regs.get .rax = 0#64
  memory : t.mem = publishedMemory s
  live : t.ms = none

private theorem swap_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bswap .q .rax, 3⟩ s =
      {s with
        regs := s.regs.set .rax (Arm64.rev64 (s.regs.get .rax))
        rip := s.rip + 3#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Value.writeView, reverse_word]

private theorem zero_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s =
      {s with regs := s.regs.set .rax 0, rip := s.rip + 5#64} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Value.writeView, Value.trunc]

structure TagEffect (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 17#64
  memory : t.mem = taggedMemory s
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none

set_option linter.unusedSimpArgs false in
private theorem tag_effect (s : Cpu) (live : s.ms = none) : TagEffect s (execute tag s) := by
  simp only [tag, readRSP, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl, step_and_reg_op .d .rax false (.imm 1) (by exact live) rfl,
    step_or_reg_op .d .rax false (.imm 2) (by exact live) rfl, step_mov_mem_reg .b _ .rax (by exact live) rfl]
  constructor <;> simp (config := {decide := true}) [Cpu.getReg, Cpu.readOperand, Value.writeView, Value.trunc,
    Size.mask, Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, Regs.set_set_same,
    BitVec.add_assoc, taggedMemory, tagValue, live]
  congr 1
  generalize s.mem.readSize .q (s.regs.get .rsp + 256#64) = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp (config := {decide := true}) [BitVec.getLsbD_and, BitVec.getLsbD_or]

private def coordinates : List Instr := [readRSP .r8 224, readRSP .r9 232, readRSP .r10 240, readRSP .r11 248]

private def coordinateRegs (s : Cpu) : Regs :=
  (((s.regs.set .r8 (s.mem.readSize .q (s.regs.get .rsp + 224#64))).set
    .r9 (s.mem.readSize .q (s.regs.get .rsp + 232#64))).set
    .r10 (s.mem.readSize .q (s.regs.get .rsp + 240#64))).set
    .r11 (s.mem.readSize .q (s.regs.get .rsp + 248#64))

set_option linter.unusedSimpArgs false in
private theorem coordinate_effect (s : Cpu) (live : s.ms = none) :
    execute coordinates s = {s with regs := coordinateRegs s, rip := s.rip + 32#64} := by
  simp only [coordinates, readRSP, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem .q .r8 _ live rfl, step_mov_reg_mem .q .r9 _ (by exact live) rfl,
    step_mov_reg_mem .q .r10 _ (by exact live) rfl, step_mov_reg_mem .q .r11 _ (by exact live) rfl]
  simp (config := {decide := true}) [Cpu.getReg, Value.writeView, Value.trunc, Size.mask, Ea.addr,
    Ea.offset, fromReg, Regs.get_set_ne, BitVec.add_assoc, coordinateRegs]

set_option linter.unusedSimpArgs false in
private theorem store_effect (s : Cpu) (r : GPR) (off : Val) (live : s.ms = none) :
    execute (storeBE r off) s = {
      s with
      regs := s.regs.set .rax (Arm64.rev64 (s.regs.get r))
      mem := s.mem.writeSize .q (s.regs.get .rbp + off) (Arm64.rev64 (s.regs.get r))
      rip := s.rip + 10#64 } := by
  simp only [storeBE, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_reg .q .rax r live, swap_effect _ (by exact live), step_mov_mem_reg .q _ .rax (by exact live) rfl]
  simp (config := {decide := true}) [Cpu.getReg, Value.writeView, Value.trunc, Size.mask, show ∀ w : Val, w &&& 0xffffffffffffffff#64 = w from fun _ => BitVec.and_allOnes, Ea.addr,
    Ea.offset, fromReg, Regs.get_set_same, Regs.get_set_ne, Regs.set_set_same, BitVec.add_assoc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem publish_effect (s : Cpu) (live : s.ms = none) : Published s (execute publish s) := by
  have body : publish = tag ++ coordinates ++ storeBE .r11 1 ++ storeBE .r10 9 ++
      storeBE .r9 17 ++ storeBE .r8 25 ++ [⟨.mov .d (.reg .rax) (.imm 0), 5⟩] := publish_code
  rw [body]
  simp only [Crypto.Poly1305.X86_64.execute_append]
  let t := execute tag s
  have tagged : TagEffect s t := tag_effect s live
  change Published s (execute _ (execute (storeBE .r8 25) (execute (storeBE .r9 17)
    (execute (storeBE .r10 9) (execute (storeBE .r11 1) (execute coordinates t))))))
  rw [coordinate_effect t tagged.live]
  rw [store_effect _ .r11 1 (by exact tagged.live)]
  rw [store_effect _ .r10 9 (by exact tagged.live)]
  rw [store_effect _ .r9 17 (by exact tagged.live)]
  rw [store_effect _ .r8 25 (by exact tagged.live)]
  simp only [show ∀ u : Cpu, execute [⟨.mov .d (.reg .rax) (.imm 0), 5⟩] u =
    step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ u from fun _ => rfl]
  rw [zero_effect _ (by exact tagged.live)]
  constructor <;> simp (config := {decide := true}) [coordinateRegs, Regs.get_set_same, Regs.get_set_ne,
    tagged.pc, tagged.stack, tagged.output, tagged.memory, tagged.live, BitVec.add_assoc,
    publishedMemory, reversedLimb]

open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.HMACSHA256.X86_64 (localAccesses)

set_option linter.unusedSimpArgs false in
private theorem tag_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (out : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents tag s = publicEvents tag t := by
  simp only [tag, readRSP, publicEvents]
  rw [step_mov_reg_mem .q .rax _ ls rfl, step_mov_reg_mem .q .rax _ lt rfl]
  rw [step_and_reg_op .d .rax false (.imm 1) (by exact ls) rfl,
    step_and_reg_op .d .rax false (.imm 1) (by exact lt) rfl]
  rw [step_or_reg_op .d .rax false (.imm 2) (by exact ls) rfl,
    step_or_reg_op .d .rax false (.imm 2) (by exact lt) rfl]
  simp (config := {decide := true}) [localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, pc, sp, out, Ea.addr, Ea.offset, fromReg, Regs.get_set_ne]

set_option linter.unusedSimpArgs false in
private theorem coordinate_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents coordinates s = publicEvents coordinates t := by
  simp only [coordinates, readRSP, publicEvents]
  rw [step_mov_reg_mem .q .r8 _ ls rfl, step_mov_reg_mem .q .r8 _ lt rfl]
  rw [step_mov_reg_mem .q .r9 _ (by exact ls) rfl, step_mov_reg_mem .q .r9 _ (by exact lt) rfl]
  rw [step_mov_reg_mem .q .r10 _ (by exact ls) rfl, step_mov_reg_mem .q .r10 _ (by exact lt) rfl]
  simp (config := {decide := true}) [localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, pc, sp, Ea.addr, Ea.offset, fromReg, Regs.get_set_ne]

set_option linter.unusedSimpArgs false in
private theorem store_public {s t : Cpu} (r : GPR) (off : Val)
    (pc : s.rip = t.rip) (out : s.regs.get .rbp = t.regs.get .rbp)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (storeBE r off) s = publicEvents (storeBE r off) t := by
  simp only [storeBE, publicEvents]
  rw [step_mov_reg_reg .q .rax r ls, step_mov_reg_reg .q .rax r lt]
  rw [swap_effect _ (by exact ls), swap_effect _ (by exact lt)]
  simp (config := {decide := true}) [localAccesses, Crypto.Poly1305.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, pc, out, Ea.addr, Ea.offset, fromReg, Regs.get_set_ne]

private def storesAndOK : List (GPR × Val) → List Instr
  | [] => [⟨.mov .d (.reg .rax) (.imm 0), 5⟩]
  | (reg, off) :: tail => storeBE reg off ++ storesAndOK tail

private theorem stores_public (store : List (GPR × Val)) {s t : Cpu} (pc : s.rip = t.rip)
    (out : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents (storesAndOK store) s = publicEvents (storesAndOK store) t := by
  induction store generalizing s t with
  | nil =>
    change [(s.rip, _, [])] = [(t.rip, _, [])]
    rw [pc]
  | cons head tail ih =>
    rcases head with ⟨r, off⟩
    rw [storesAndOK, publicEvents_append, publicEvents_append, store_public r off pc out ls lt]
    have stays (u : Cpu) (live : u.ms = none) :
        (execute (storeBE r off) u).rip = u.rip + 10#64 ∧
        (execute (storeBE r off) u).regs.get .rbp = u.regs.get .rbp ∧
        (execute (storeBE r off) u).ms = none := by
      rw [store_effect u r off live]
      exact ⟨rfl, by simp [Regs.get_set_ne], live⟩
    have a := stays s ls
    have b := stays t lt
    rw [ih (a.1.trans ((congrArg (· + 10#64) pc).trans b.1.symm))
      (a.2.1.trans (out.trans b.2.1.symm)) a.2.2 b.2.2]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem publish_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (out : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents publish s = publicEvents publish t := by
  let pairs : List (GPR × Val) := [(.r11, 1), (.r10, 9), (.r9, 17), (.r8, 25)]
  have body : publish = tag ++ (coordinates ++ storesAndOK pairs) := by
    rw [publish_code]
    rfl
  have a := tag_effect s ls
  have b := tag_effect t lt
  have loc : (execute tag s).rip = (execute tag t).rip :=
    a.pc.trans ((congrArg (· + 17#64) pc).trans b.pc.symm)
  have stk : (execute tag s).regs.get .rsp = (execute tag t).regs.get .rsp :=
    a.stack.trans (sp.trans b.stack.symm)
  have dst : (execute tag s).regs.get .rbp = (execute tag t).regs.get .rbp :=
    a.output.trans (out.trans b.output.symm)
  rw [body, publicEvents_append, publicEvents_append, tag_public pc sp out ls lt]
  rw [publicEvents_append, publicEvents_append, coordinate_public loc stk a.live b.live]
  have bp : (execute coordinates (execute tag s)).regs.get .rbp =
      (execute coordinates (execute tag t)).regs.get .rbp := by
    rw [coordinate_effect _ a.live, coordinate_effect _ b.live]
    simpa [coordinateRegs, Regs.get_set_ne] using dst
  have cpc : (execute coordinates (execute tag s)).rip = (execute coordinates (execute tag t)).rip := by
    rw [coordinate_effect _ a.live, coordinate_effect _ b.live]
    exact congrArg (· + 32#64) loc
  have cl : (execute coordinates (execute tag s)).ms = none := by rw [coordinate_effect _ a.live]; exact a.live
  have cr : (execute coordinates (execute tag t)).ms = none := by rw [coordinate_effect _ b.live]; exact b.live
  rw [stores_public pairs cpc bp cl cr]

open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append load_word_accesses save_word_accesses)
open Crypto.P256.ModPow.X86_64 (empty_grant)

private theorem onlyGrant {a : Authority} {s : Cpu} {i : Instr} {access : DataAccess}
    (seen : Crypto.Poly1305.X86_64.localAccesses s i = some [access]) (allowed : DataPermitted a access) :
    ∃ events, Crypto.Poly1305.X86_64.localAccesses s i = some events ∧ ∀ g ∈ events, DataPermitted a g :=
  ⟨[access], seen, fun _ hit => (List.mem_singleton.mp hit).symm ▸ allowed⟩

private theorem tag_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (rd : DataPermitted a ⟨false, s.regs.get .rsp + 256#64, 8⟩)
    (wr : DataPermitted a ⟨true, s.regs.get .rbp, 1⟩) : DataGrants a tag s := by
  simp only [tag, DataGrants]
  refine ⟨onlyGrant (load_word_accesses _ .rax .rsp 256 8) rd, empty_grant rfl, empty_grant rfl, ?_, trivial⟩
  rw [show readRSP .rax 256 = ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 256)), 8⟩ from rfl,
    step_mov_reg_mem .q .rax _ live rfl, step_and_reg_op .d .rax false (.imm 1) (by exact live) rfl,
    step_or_reg_op .d .rax false (.imm 2) (by exact live) rfl]
  refine onlyGrant ?_ wr
  simp [Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg,
    Cpu.getReg, Regs.get_set_ne]

private theorem coordinate_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (rd : ∀ off : Val, off = 224#64 ∨ off = 232#64 ∨ off = 240#64 ∨ off = 248#64 →
      DataPermitted a ⟨false, s.regs.get .rsp + off, 8⟩) : DataGrants a coordinates s := by
  simp only [coordinates, DataGrants]
  refine ⟨onlyGrant (load_word_accesses _ .r8 .rsp 224 8) (rd 224 (Or.inl rfl)), ?_⟩
  rw [show readRSP .r8 224 = ⟨.mov .q (.reg .r8) (.mem (fromReg .rsp 224)), 8⟩ from rfl,
    step_mov_reg_mem .q .r8 _ live rfl]
  refine ⟨onlyGrant (load_word_accesses _ .r9 .rsp 232 8) ?_, ?_⟩
  · simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rsp)] using rd 232 (Or.inr (Or.inl rfl))
  rw [show readRSP .r9 232 = ⟨.mov .q (.reg .r9) (.mem (fromReg .rsp 232)), 8⟩ from rfl,
    step_mov_reg_mem .q .r9 _ (by exact live) rfl]
  refine ⟨onlyGrant (load_word_accesses _ .r10 .rsp 240 8) ?_, ?_⟩
  · simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rsp),
      Regs.get_set_ne _ _ _ _ (by decide : GPR.r9 ≠ .rsp)] using rd 240 (Or.inr (Or.inr (Or.inl rfl)))
  rw [show readRSP .r10 240 = ⟨.mov .q (.reg .r10) (.mem (fromReg .rsp 240)), 8⟩ from rfl,
    step_mov_reg_mem .q .r10 _ (by exact live) rfl]
  refine ⟨onlyGrant (load_word_accesses _ .r11 .rsp 248 8) ?_, trivial⟩
  simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.r9 ≠ .rsp),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.r10 ≠ .rsp)] using rd 248 (Or.inr (Or.inr (Or.inr rfl)))

private theorem store_grants {a : Authority} {s : Cpu} (r : GPR) (off : Val) (live : s.ms = none)
    (wr : DataPermitted a ⟨true, s.regs.get .rbp + off, 8⟩) :
    DataGrants a (storeBE r off) s := by
  simp only [storeBE, DataGrants]
  refine ⟨empty_grant rfl, empty_grant rfl, ?_, trivial⟩
  rw [step_mov_reg_reg .q .rax r live, swap_effect _ (by exact live)]
  exact onlyGrant (save_word_accesses _ .rbp off .rax 4)
    (by simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp)] using wr)

private theorem stores_grants {a : Authority} (stores : List (GPR × Val)) (s : Cpu) (live : s.ms = none)
    (wr : ∀ entry ∈ stores, DataPermitted a ⟨true, s.regs.get .rbp + entry.2, 8⟩) :
    DataGrants a (storesAndOK stores) s := by
  induction stores generalizing s with
  | nil => exact ⟨empty_grant rfl, trivial⟩
  | cons entry tail ih =>
    rw [storesAndOK, data_grants_append]
    refine ⟨store_grants entry.1 entry.2 live (wr entry List.mem_cons_self), ?_⟩
    rw [store_effect _ _ _ live]
    refine ih _ (by exact live) ?_
    intro next hit
    simpa only [Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp)] using
      wr next (List.mem_cons_of_mem _ hit)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem publish_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (rd : ∀ i, 224 ≤ i → i + 8 ≤ 288 → DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 i, 8⟩)
    (tagWrite : DataPermitted a ⟨true, s.regs.get .rbp, 1⟩)
    (wr : ∀ i, i + 8 ≤ 33 → DataPermitted a ⟨true, s.regs.get .rbp + BitVec.ofNat 64 i, 8⟩) :
    DataGrants a publish s := by
  let tagged := execute tag s
  have t := tag_effect s live
  have coordinatesReady : DataGrants a coordinates tagged := by
    apply coordinate_grants t.live
    intro off which
    rw [show tagged.regs.get .rsp = _ from t.stack]
    rcases which with rfl | rfl | rfl | rfl
    · exact rd 224 (by decide) (by decide)
    · exact rd 232 (by decide) (by decide)
    · exact rd 240 (by decide) (by decide)
    · exact rd 248 (by decide) (by decide)
  let pairs : List (GPR × Val) := [(.r11, 1), (.r10, 9), (.r9, 17), (.r8, 25)]
  have body : publish = tag ++ (coordinates ++ storesAndOK pairs) := by
    rw [publish_code]
    rfl
  rw [body, data_grants_append, data_grants_append]
  refine ⟨tag_grants live (rd 256 (by decide) (by decide)) tagWrite, coordinatesReady, ?_⟩
  change DataGrants a (storesAndOK pairs) (execute coordinates tagged)
  rw [coordinate_effect tagged t.live]
  refine stores_grants pairs _ (by exact t.live) ?_
  intro item member
  have addr : (coordinateRegs tagged).get .rbp = s.regs.get .rbp := by
    simpa [coordinateRegs, Regs.get_set_ne] using t.output
  change DataPermitted a ⟨true, (coordinateRegs tagged).get .rbp + item.2, 8⟩
  rw [addr]
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact wr 1 (by decide)
  · exact wr 9 (by decide)
  · exact wr 17 (by decide)
  · exact wr 25 (by decide)

end Discv5.Imported.Secp256k1PublicKey.X86_64
