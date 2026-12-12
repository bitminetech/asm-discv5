import ImportedProofs.Discv5ChallengeNew.X86_64.CopyNative
import Models.Discv5NodeAddX86_64Contract

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

theorem findSupported {i : Instr} (member : i ∈ NodeFind.X86_64.instructions) :
    Random.X86_64.Supported i := by
  simp only [NodeFind.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (.scalar ⟨.push .rbx, rfl⟩)
  · exact .inl (.scalar ⟨.push .rbp, rfl⟩)
  · exact .inl (.scalar ⟨.push .r12, rfl⟩)
  · exact .inl (.scalar ⟨.push .r13, rfl⟩)
  · exact .inl (.scalar ⟨.push .r14, rfl⟩)
  · exact .inl (.scalar ⟨.push .r15, rfl⟩)
  · exact .inl (.scalar ⟨.bin .sub .q (.reg .rsp) (.imm 8), rfl⟩)
  · exact .inl (.scalar ⟨.mov .q (.reg .r15) (.reg .rdi), rfl⟩)
  · exact .inl (.scalar ⟨.mov .q (.reg .rbx) (.reg .rsi), rfl⟩)
  · exact .inl (.scalar ⟨.mov .q (.reg .r12) (.mem (NodeFind.X86_64.relative .r15 8)), rfl⟩)
  · exact .inl (.scalar ⟨.bin .add .q (.reg .r12) (.imm 0x830), rfl⟩)
  · exact .inl (.scalar ⟨.mov .d (.reg .r13) (.imm 442), rfl⟩)
  · exact .inl (.scalar ⟨.bin .cmp .b (.mem (NodeFind.X86_64.relative .r12 104)) (.imm 0), rfl⟩)
  · exact .inl (.scalar ⟨.branch .e 26, rfl⟩)
  · exact .inl (.scalar ⟨.mov .q (.reg .rdi) (.reg .r12), rfl⟩)
  · exact .inl (.scalar ⟨.mov .q (.reg .rsi) (.reg .rbx), rfl⟩)
  · exact .inl (.scalar ⟨.mov .d (.reg .rdx) (.imm 32), rfl⟩)
  · exact .inl (.call ⟨-7757, rfl⟩)
  · exact .inl (.scalar ⟨.bin .test .q (.reg .rax) (.reg .rax), rfl⟩)
  · exact .inl (.scalar ⟨.branch .e 5, rfl⟩)
  · exact .inl (.scalar ⟨.mov .q (.reg .rax) (.reg .r12), rfl⟩)
  · exact .inl (.scalar ⟨.jump 14, rfl⟩)
  · exact .inl (.scalar ⟨.bin .add .q (.reg .r12) (.imm 448), rfl⟩)
  · exact .inl (.scalar ⟨.count false .q (.reg .r13), rfl⟩)
  · exact .inl (.scalar ⟨.branch .ne (-46), rfl⟩)
  · exact .inl (.scalar ⟨.bin .xor .d (.reg .rax) (.reg .rax), rfl⟩)
  · exact .inl (.scalar ⟨.bin .add .q (.reg .rsp) (.imm 8), rfl⟩)
  · exact .inl (.scalar ⟨.pop .r15, rfl⟩)
  · exact .inl (.scalar ⟨.pop .r14, rfl⟩)
  · exact .inl (.scalar ⟨.pop .r13, rfl⟩)
  · exact .inl (.scalar ⟨.pop .r12, rfl⟩)
  · exact .inl (.scalar ⟨.pop .rbp, rfl⟩)
  · exact .inl (.scalar ⟨.pop .rbx, rfl⟩)
  · exact .inl (.scalar ⟨.ret, rfl⟩)

inductive FindForm (i : Instr) : Prop where
  | known : Random.X86_64.Supported i → FindForm i
  | byte : i = ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩ → FindForm i
  | result : i = ⟨.setcc .e (.reg .rax), 3⟩ → FindForm i

theorem compareSupported {i : Instr} (member : i ∈ Discv5.Model.ByteEqual.X86_64.instructions) :
    FindForm i := by
  simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .known (.inl (.scalar ⟨.bin .xor .d (.reg .rax) (.reg .rax), rfl⟩))
  · exact .known (.inl (.scalar ⟨.bin .xor .d (.reg .r8) (.reg .r8), rfl⟩))
  · exact .known (.inl (.scalar ⟨.bin .test .q (.reg .rdx) (.reg .rdx), rfl⟩))
  · exact .known (.inl (.scalar ⟨.branch .e 19, rfl⟩))
  · exact .byte rfl
  · exact .known (.inl (.scalar ⟨.bin .xor .b (.reg .rcx) (.mem { base := some .rsi }), rfl⟩))
  · exact .known (.inl (.scalar ⟨.bin .or .q (.reg .r8) (.reg .rcx), rfl⟩))
  · exact .known (.inl (.scalar ⟨.count true .q (.reg .rdi), rfl⟩))
  · exact .known (.inl (.scalar ⟨.count true .q (.reg .rsi), rfl⟩))
  · exact .known (.inl (.scalar ⟨.count false .q (.reg .rdx), rfl⟩))
  · exact .known (.inl (.scalar ⟨.jump (-24), rfl⟩))
  · exact .known (.inl (.scalar ⟨.bin .test .q (.reg .r8) (.reg .r8), rfl⟩))
  · exact .result rfl
  · exact .known (.inl (.scalar ⟨.ret, rfl⟩))

private theorem relativePC {pc base : Val} {off : Nat}
    (h : (pc - base).toNat = off) : pc = base + BitVec.ofNat 64 off := by
  rw [← h, BitVec.ofNat_toNat]
  bv_omega

private theorem compare_fetched {s v : Cpu} {sha d a}
    (entry : Entry s sha d a) (frame : Frame s v.mem) {i : Instr}
    (got : Discv5.Model.ByteEqual.X86_64.fetch
      (NodeFind.X86_64.target (nodeFindBase s.rip)) v = some i) :
    i ∈ Discv5.Model.ByteEqual.X86_64.instructions := by
  let base := NodeFind.X86_64.target (nodeFindBase s.rip)
  let off := (v.rip - base).toNat
  have siteExists := Option.bind_eq_some_iff.mp got
  obtain ⟨site, selected, _⟩ := siteExists
  change (List.finRange 14).find? (fun site => Discv5.Model.ByteEqual.X86_64.offsets[site.val]! == off) =
    some site at selected
  have test := List.find?_some selected
  have loc : Discv5.Model.ByteEqual.X86_64.offsets[site.val]! = off := beq_iff_eq.mp test
  have here : v.rip = Discv5.Model.ByteEqual.X86_64.sitePC base site := by
    unfold Discv5.Model.ByteEqual.X86_64.sitePC
    exact relativePC loc.symm
  have word := Discv5.Model.ByteEqual.X86_64.fetch_instruction (frame.compareLoaded entry) site here
  rw [got] at word
  injection word with identified
  rw [identified, getElem!_pos Discv5.Model.ByteEqual.X86_64.instructions site.val site.isLt]
  exact List.getElem_mem site.isLt

theorem find_fetched {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    (frame : Frame s v.mem) {i : Instr} (got : NodeFind.X86_64.fetch (nodeFindBase s.rip) v = some i) :
    i ∈ NodeFind.X86_64.instructions ∨ i ∈ Discv5.Model.ByteEqual.X86_64.instructions := by
  let base := nodeFindBase s.rip
  let off := (v.rip - base).toNat
  have same : NodeFind.X86_64.fetch base v =
      (if off < NodeFind.Image.x86_64.length then
        if off ∈ NodeFind.X86_64.offsets then
          NodeFind.X86_64.decode ((NodeFind.X86_64.memoryImage base v.mem).drop off)
        else none
      else Discv5.Model.ByteEqual.X86_64.fetch (NodeFind.X86_64.target base) v) := rfl
  by_cases insider : off < NodeFind.Image.x86_64.length
  · left
    by_cases member : off ∈ NodeFind.X86_64.offsets
    · obtain ⟨k, bound, atOff⟩ := List.mem_iff_getElem.mp member
      let site : NodeFind.X86_64.Site := ⟨k, bound⟩
      have here : v.rip = NodeFind.X86_64.sitePC base site := by
        unfold NodeFind.X86_64.sitePC
        rw [getElem!_pos NodeFind.X86_64.offsets site.val site.isLt]
        change v.rip = base + BitVec.ofNat 64 NodeFind.X86_64.offsets[k]
        rw [atOff]
        exact relativePC rfl
      have word := NodeFind.X86_64.fetch_site base v site (frame.findLoaded entry) here
      rw [got] at word
      injection word with identified
      rw [identified, NodeFind.X86_64.instructionAt, getElem!_pos NodeFind.X86_64.instructions site.val site.isLt]
      exact List.getElem_mem site.isLt
    · change NodeFind.X86_64.fetch base v = some i at got
      rw [same, if_pos insider, if_neg member] at got
      cases got
  · right
    apply compare_fetched entry frame
    change NodeFind.X86_64.fetch base v = some i at got
    rwa [same, if_neg insider] at got

def findData (o : NodeFind.X86_64.Access) : List DataAccess :=
  (o.read.toList.map (fun w => ⟨false, w.1, w.2⟩)) ++
    (o.write.toList.map (fun w => ⟨true, w.1, w.2⟩))

theorem findReads (o : NodeFind.X86_64.Access) {p : Val}
    (read : ObservedByte (findData o) false p) : (findAccess o).reads p := by
  obtain ⟨access, listed, kind, i, bound, rfl⟩ := read
  rcases List.mem_append.mp listed with list | list
  · obtain ⟨⟨address, bytes⟩, present, rfl⟩ := List.mem_map.mp list
    exact .inr ⟨address, bytes, Option.mem_toList.mp present, i, bound, rfl⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp list
    cases kind

theorem findWrites (o : NodeFind.X86_64.Access) {p : Val}
    (write : ObservedByte (findData o) true p) : (findAccess o).writes p := by
  obtain ⟨access, listed, kind, i, bound, rfl⟩ := write
  rcases List.mem_append.mp listed with list | list
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp list
    cases kind
  · obtain ⟨⟨address, bytes⟩, present, rfl⟩ := List.mem_map.mp list
    exact ⟨address, bytes, Option.mem_toList.mp present, i, bound, rfl⟩

def searchByte : Instr := ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩
def searchResult : Instr := ⟨.setcc .e (.reg .rax), 3⟩

theorem findObserved {i : Instr}
    (member : i ∈ NodeFind.X86_64.instructions ∨ i ∈ Discv5.Model.ByteEqual.X86_64.instructions)
    (v : Cpu) (isByte : i ≠ searchByte) (isResult : i ≠ searchResult) :
    Random.X86_64.accesses i v = some (findData (NodeFind.X86_64.observe v i)) := by
  rcases member with own | child
  · simp only [NodeFind.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst i <;> rfl
  · simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at child
    rcases child with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst i <;> first | rfl | exact (isByte rfl).elim | exact (isResult rfl).elim

private theorem byteStep (v : Cpu) (live : v.ms = none) :
    step searchByte v = {v with
      regs := v.regs.set .rcx (Value.zext .b (v.mem.readSize .b v.regs.rdi)),
      rip := v.rip + 3#64} := by
  simp [searchByte, step, Cpu.stopped, Op.lockIllegal, live, Cpu.readOperand, Cpu.setReg,
    Cpu.readMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.zext, Value.writeView,
    Value.trunc, Size.mask]
  rw [BitVec.and_assoc]
  rfl

private theorem resultStep (v : Cpu) (live : v.ms = none) :
    step searchResult v = {v with
      regs := v.regs.set .rax (Value.writeView .b v.regs.rax (if Cc.e.eval v.flags then 1#64 else 0#64)),
      rip := v.rip + 3#64} := by
  simp [searchResult, step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg,
    Cpu.setRip, Cpu.writeOperand, Regs.get]

theorem find_effect {v : Cpu} {m : Mem} {i : Instr}
    (member : i ∈ NodeFind.X86_64.instructions ∨ i ∈ Discv5.Model.ByteEqual.X86_64.instructions)
    (live : v.ms = none) (forward : v.flags.df = false)
    (same : ReadsAgree (findData (NodeFind.X86_64.observe v i)) v.mem m) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → (findAccess (NodeFind.X86_64.observe v i)).writes p) ∧
      (step i v).mem = effect.apply v.mem ∧
      step i {v with mem := m} = {step i v with mem := effect.apply m} := by
  by_cases byte : i = searchByte
  · subst i
    have read : m.readSize .b v.regs.rdi = v.mem.readSize .b v.regs.rdi := by
      have h := same v.regs.rdi (by
        refine ⟨⟨false, v.regs.rdi, 1⟩, ?_, rfl, 0, by change 0 < 1; decide, by simp⟩
        simp [findData, NodeFind.X86_64.observe, searchByte, Ea.addr, Ea.offset, Regs.get])
      simp [Mem.readSize, Mem.readN, Size.bytes, h]
    refine ⟨.none, fun _ bad => bad.elim, ?_, ?_⟩
    · rw [byteStep _ live]; rfl
    · rw [byteStep v live, byteStep {v with mem := m} live]
      simp [MemoryEffect.apply, read]
  by_cases result : i = searchResult
  · subst i
    refine ⟨.none, fun _ bad => bad.elim, ?_, ?_⟩
    · rw [resultStep _ live]; rfl
    · rw [resultStep v live, resultStep {v with mem := m} live]; rfl
  have form : Random.X86_64.Supported i := by
    rcases member with own | child
    · exact findSupported own
    · cases compareSupported child with
      | known support => exact support
      | byte eq => exact (byte eq).elim
      | result eq => exact (result eq).elim
  obtain ⟨effect, touched, frame, overlay⟩ := Random.X86_64.effect_of i v m _
    form live forward (findObserved member v byte result) same
  exact ⟨effect, fun _ wrote => findWrites _ (touched _ wrote), frame, overlay⟩

private theorem fs_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).fsBase = if p then a.fsBase else b.fsBase := by split <;> rfl
private theorem gs_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).gsBase = if p then a.gsBase else b.gsBase := by split <;> rfl

private theorem df_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).flags.df = if p then a.flags.df else b.flags.df := by split <;> rfl
private theorem oracle_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).oracle.bits = if p then a.oracle.bits else b.oracle.bits := by split <;> rfl

private theorem xmm_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).xmm = if p then a.xmm else b.xmm := by split <;> rfl

private theorem mmx_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).mmx = if p then a.mmx else b.mmx := by split <;> rfl

private theorem mxcsr_ite (p : Prop) [Decidable p] (a b : Cpu) :
    (if p then a else b).mxcsr = if p then a.mxcsr else b.mxcsr := by split <;> rfl

set_option maxHeartbeats 3000000 in
private theorem shift_df (k : ShiftKind) (sz : Size) (a r : Val) (n : Nat)
    (cf ofl af : Bool) (f : Flags) : (Flags.shiftFlags k sz a r n cf ofl af f).df = f.df := rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 7000 in
set_option maxHeartbeats 3000000 in
private theorem ordinary_projections (s : Cpu) (i : Instr) (allowed : NodeAdd.X86_64.platformOrdinary i.op = true) :
    (step i s).fsBase = s.fsBase ∧ (step i s).gsBase = s.gsBase ∧
    (step i s).flags.df = s.flags.df ∧ (step i s).oracle.bits = s.oracle.bits ∧
    (step i s).xmm = s.xmm ∧ (step i s).mmx = s.mmx ∧ (step i s).mxcsr = s.mxcsr := by
  cases i with
  | mk op len =>
    cases op <;> simp only [NodeAdd.X86_64.platformOrdinary,Bool.false_eq_true] at allowed
    all_goals repeat first | cases ‹Operand›
    all_goals simp [step,Cpu.stopped,Cpu.halt,Cpu.setRip,Cpu.setReg,Cpu.writeMem,
      Cpu.writeMem128,Cpu.writeOperand,Cpu.readOperand,Cpu.push,Cpu.popValue,
      Cpu.setRipChecked,Cpu.undefBits,Cpu.undefBit,Cpu.setFlags,stringIter,stepVex]
    all_goals simp only [fs_ite,gs_ite,df_ite,oracle_ite,xmm_ite,mmx_ite,mxcsr_ite]
    all_goals try cases ‹Operand›
    all_goals try cases ‹BinKind›
    all_goals try cases ‹UnKind›
    all_goals try cases ‹JmpTarget›
    all_goals try cases ‹Size›
    all_goals simp_all [Cpu.setReg,Cpu.writeMem,Cpu.writeOperand,Cpu.halt,Cpu.setRip,
      Cpu.undefBit,Cpu.setFlags,Cpu.setRipChecked,fs_ite,gs_ite,df_ite,oracle_ite,xmm_ite,mmx_ite,mxcsr_ite,Flags.add,Flags.sub,
      Flags.logic,Flags.fromResult,shift_df,Flags.adc,Flags.sbb,Flags.inc,Flags.dec,Flags.neg,Flags.mulFlags,Oracle.draw]

theorem ordinary_platform (v : Cpu) (i : Instr)
    (allowed : NodeAdd.X86_64.platformOrdinary i.op = true) :
    platformState (step i v) = platformState v := by
  obtain ⟨fs, gs, df, _, xmm, mmx, mxcsr⟩ := ordinary_projections v i allowed
  simp [platformState, fs, gs, df, xmm, mmx, mxcsr]

theorem findPlatform {i : Instr}
    (member : i ∈ NodeFind.X86_64.instructions ∨ i ∈ Discv5.Model.ByteEqual.X86_64.instructions)
    (v : Cpu) : platformState (step i v) = platformState v := by
  have allowed : NodeAdd.X86_64.platformOrdinary i.op = true := by
    rcases member with h | h
    · exact (by decide +kernel : ∀ j ∈ NodeFind.X86_64.instructions,
        NodeAdd.X86_64.platformOrdinary j.op = true) i h
    · exact (by decide +kernel : ∀ j ∈ Discv5.Model.ByteEqual.X86_64.instructions,
        NodeAdd.X86_64.platformOrdinary j.op = true) i h
  exact ordinary_platform v i allowed

private theorem compare_fetch_overlay {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    {i : Instr} (got : Discv5.Model.ByteEqual.X86_64.fetch
      (NodeFind.X86_64.target (nodeFindBase s.rip)) v = some i) (m : Mem)
    (kept : KeepsBorrowed (scope s sha) v.mem.read m.read) :
    Discv5.Model.ByteEqual.X86_64.fetch (NodeFind.X86_64.target (nodeFindBase s.rip))
      {v with mem := m} = some i := by
  let base := NodeFind.X86_64.target (nodeFindBase s.rip)
  let off := (v.rip - base).toNat
  obtain ⟨site, selected, original⟩ := Option.bind_eq_some_iff.mp got
  apply Option.bind_eq_some_iff.mpr
  refine ⟨site, selected, ?_⟩
  change (List.finRange 14).find? (fun site => Discv5.Model.ByteEqual.X86_64.offsets[site.val]! == off) =
    some site at selected
  have test := List.find?_some selected
  have loc : Discv5.Model.ByteEqual.X86_64.offsets[site.val]! = off := beq_iff_eq.mp test
  have here : v.rip = base + BitVec.ofNat 64 Discv5.Model.ByteEqual.X86_64.offsets[site.val]! :=
    relativePC loc.symm
  let width := Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len
  have bytes : Discv5.Model.ByteEqual.X86_64.codeBytes m v.rip width =
      Discv5.Model.ByteEqual.X86_64.codeBytes v.mem v.rip width := by
    unfold Discv5.Model.ByteEqual.X86_64.codeBytes
    apply List.map_congr_left
    intro j inside
    have resident : compareCode s ∈ codeRegions s sha := by simp [compareCode, codeRegions]
    have fits : ∀ k : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[k.val]! +
        Discv5.Model.ByteEqual.X86_64.instructions[k.val]!.len ≤
        Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
    have bound : Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + j <
        (compareCode s).bytes := by
      have dj : j < width := List.mem_range.mp inside
      have total := fits site
      change _ < Discv5.Model.ByteEqual.Image.x86_64Bytes.length
      dsimp only [width] at dj
      omega
    rw [here, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply congrArg UInt8.ofBitVec
    exact kept _ (.inl (shared_code resident (caller_region_contains_offset _
      (entry.codeValid _ resident) _ bound)))
  change Discv5.Model.ByteEqual.X86_64.decode
    (Discv5.Model.ByteEqual.X86_64.codeBytes m v.rip width) = some i
  rw [bytes]
  exact original

theorem find_fetch_overlay {s v : Cpu} {sha d a} (entry : Entry s sha d a) {i : Instr}
    (got : NodeFind.X86_64.fetch (nodeFindBase s.rip) v = some i) (m : Mem)
    (kept : KeepsBorrowed (scope s sha) v.mem.read m.read) :
    NodeFind.X86_64.fetch (nodeFindBase s.rip) {v with mem := m} = some i := by
  have resident : findCode s ∈ codeRegions s sha := by simp [findCode, codeRegions]
  have image : NodeFind.X86_64.memoryImage (nodeFindBase s.rip) m =
      NodeFind.X86_64.memoryImage (nodeFindBase s.rip) v.mem := by
    unfold NodeFind.X86_64.memoryImage
    apply List.map_congr_left
    intro j inside
    apply congrArg UInt8.ofBitVec
    exact kept _ (.inl (shared_code resident (caller_region_contains_offset _
      (entry.codeValid _ resident) j (List.mem_range.mp inside))))
  by_cases portion : (v.rip - nodeFindBase s.rip).toNat < NodeFind.Image.x86_64.length
  · simpa only [NodeFind.X86_64.fetch, if_pos portion, image] using got
  · have child := compare_fetch_overlay entry (by simpa only [NodeFind.X86_64.fetch, if_neg portion] using got) m kept
    simpa only [NodeFind.X86_64.fetch, if_neg portion] using child

theorem find_write_stack {s u t : Cpu} {sha d a} {trace} (entry : Entry s sha d a)
    (call : FindCall s u) (actual : NodeFind.X86_64.Completed u t trace)
    (o : NodeFind.X86_64.Access) (seen : o ∈ trace) {p : Val}
    (writes : (findAccess o).writes p) : (stackBytes s).Contains p := by
  have grant := (_root_.X86_64.discv5_node_find.equal.memorySafety _ _ _ _
    (find_entry entry call) actual).1 o seen
  obtain ⟨base, len, event, i, bound, rfl⟩ := writes
  have place := (grant.2.2 base len event i bound).1
  rw [call.stack] at place
  exact find_stack_within entry place

inductive FindSchedule {scope : BorrowScope} (env : Environment scope) (base stop : Val) :
    Nat → Cpu → List NodeFind.X86_64.Access → Cpu → Prop
  | nil (tick : Nat) (s : Cpu) : FindSchedule env base stop tick s [] s
  | step {tick : Nat} {s next t : Cpu} {i : Instr} {o : NodeFind.X86_64.Access} {tail} :
      s.ms = none → s.rip ≠ stop → NodeFind.X86_64.fetch base {s with mem := env.memory tick s} = some i →
      NodeFind.X86_64.observe {s with mem := env.memory tick s} i = o →
      X86.step i {s with mem := env.memory tick s} = next →
      (∀ p, ¬(findAccess o).writes p → next.mem.read p = (env.memory tick s).read p) →
      ¬DataRace (findAccess o) (env.event tick s) →
      FindSchedule env base stop (tick + 1) next tail t →
      FindSchedule env base stop tick s (o :: tail) t

theorem find_schedule {s u v t : Cpu} {sha d a} {trace}
    (entry : Entry s sha d a)
    (run : NodeFind.X86_64.Replay (nodeFindBase s.rip) (NodeFind.X86_64.continuation u) v trace t)
    (forward : v.flags.df = false) (frame : Frame s v.mem)
    (grants : ∀ o ∈ trace, CallAccess (scope s sha) (findAccess o))
    (writes : ∀ o ∈ trace, ∀ p, (findAccess o).writes p → (stackBytes s).Contains p)
    (env : Environment (scope s sha)) (tick : Nat) (m : Mem)
    (preserved : KeepsBorrowed (scope s sha) v.mem.read m.read) :
    ∃ final, FindSchedule env (nodeFindBase s.rip) (NodeFind.X86_64.continuation u) tick
      {v with mem := m} trace {t with mem := final} ∧
      KeepsBorrowed (scope s sha) t.mem.read final.read := by
  induction run generalizing tick m with
  | done => exact ⟨m, .nil _ _, preserved⟩
  | @next v t i tail live before fetched rest ih =>
    let actual := {v with mem := m}
    let peer := env.memory tick actual
    let receipt := NodeFind.X86_64.observe v i
    have grant := grants receipt List.mem_cons_self
    have same := preserved.trans (env.keeps tick actual)
    have retry := find_fetch_overlay entry fetched peer same
    have shape := find_fetched entry frame fetched
    obtain ⟨effect, touched, memEq, next⟩ := find_effect shape live forward
      (fun _ read => same _ (grant.1 _ (findReads receipt read)))
    have keepAfter : KeepsBorrowed (scope s sha) (X86.step i v).mem.read (effect.apply peer).read := by
      rw [memEq]
      exact effect.keeps same
    have nextForward : (X86.step i v).flags.df = false := by
      have platform := findPlatform shape v
      simp only [platformState, Prod.mk.injEq] at platform
      exact platform.2.2.2.2.2.trans forward
    have nextFrame : Frame s (step i v).mem := by
      intro p outside
      rw [memEq]
      apply (effect.frame v.mem p ?_).trans (frame p outside)
      exact fun touchedAt => outside ⟨stackBytes s, by simp,
        writes _ List.mem_cons_self _ (touched p touchedAt)⟩
    obtain ⟨last, replay, result⟩ := ih nextForward nextFrame
      (fun o present => grants o (List.mem_cons_of_mem _ present))
      (fun o present => writes o (List.mem_cons_of_mem _ present)) (tick + 1) (effect.apply peer) keepAfter
    refine ⟨last, .step live before retry ?_ next ?_ ?_ replay, result⟩
    · rcases i with ⟨op, len⟩
      cases op <;> rfl
    · intro p outside
      exact effect.frame _ _ (fun write => outside (touched _ write))
    · exact borrow_accesses_race_free _ _ _ grant (env.permitted tick actual)

end Discv5.ChallengeNew.X86_64
