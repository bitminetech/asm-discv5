import Proofs.Discv5CandidateInsertX86_64FindEntry
import Proofs.Discv5CandidateInsertX86_64Lift

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

theorem find_absent_caller_site (base : Address) (s : Cpu) (i : Site)
    (atPC : s.rip = sitePC base i) :
    Discv5.CandidateFind.X86_64.fetch (findPC base) s = none := by
  have first : ∀ j : Site, ¬ (BitVec.ofNat 64 offsets[j.val]! + 160#64).toNat < Discv5.CandidateFind.Image.x86_64Bytes.length := by decide +kernel
  have second : ∀ j : Site, Discv5.Model.ByteEqual.X86_64.siteAt
      (BitVec.ofNat 64 offsets[j.val]! + 11232#64).toNat = none := by decide +kernel
  have arith1 (off : Address) : base + off - findPC base = off + 160#64 := by
    simpa [findPC] using relative_difference base off 0#64 160#64
  have arith2 (off : Address) : base + off - equalPC base = off + 11232#64 := by
    simpa [equalPC] using relative_difference base off 0#64 11232#64
  unfold Discv5.CandidateFind.X86_64.fetch
  rw [atPC]
  change (if (base + BitVec.ofNat 64 offsets[i.val]! - findPC base).toNat < _ then _ else _) = _
  rw [arith1, if_neg (first i), find_target]
  unfold Discv5.Model.ByteEqual.X86_64.fetch
  rw [atPC]
  change (do let site ← Discv5.Model.ByteEqual.X86_64.siteAt (base + BitVec.ofNat 64 offsets[i.val]! - equalPC base).toNat; _) = _
  rw [arith2, second i]
  rfl

theorem find_fetch_outside (base : Address) (s : Cpu) (inst : Instr)
    (fetched : Discv5.CandidateFind.X86_64.fetch (findPC base) s = some inst) :
    fetch base s = none := by
  unfold fetch
  dsimp only
  split
  next member =>
    obtain ⟨n, bound, value⟩ := List.getElem_of_mem member
    have bound73 : n < 73 := by simpa [offsets] using bound
    let site : Site := ⟨n, bound73⟩
    have eq : offsets[site.val]! = (s.rip - base).toNat := by
      change offsets[n]! = _
      rw [getElem!_pos offsets n bound, value]
    have atPC : s.rip = sitePC base site := by
      unfold sitePC
      rw [eq, BitVec.ofNat_toNat]
      rw [BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have absent := find_absent_caller_site base s site atPC
    rw [fetched] at absent
    contradiction
  next _ => rfl

private def candidateRel32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

private def candidateDecode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | 0x48 :: 0x89 :: 0xfb :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0xf5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | 0x45 :: 0x31 :: 0xe4 :: _ => some ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩
  | 0x4c :: 0x3b :: 0x63 :: 0x30 :: _ => some ⟨.bin .cmp .q (.reg .r12) (.mem (Discv5.CandidateFind.X86_64.relative .rbx 48)), 4⟩
  | 0x73 :: 0x28 :: _ => some ⟨.jcc .ae 40, 2⟩
  | 0x4d :: 0x6b :: 0xec :: 0x70 :: _ => some ⟨.imulr .q .r13 (.reg .r12) (some 112), 4⟩
  | 0x4e :: 0x8d :: 0x6c :: 0x2b :: 0x38 :: _ => some ⟨.lea .q .r13 {base := some .rbx, index := some .r13, disp := 56}, 5⟩
  | 0x4c :: 0x89 :: 0xef :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0xba :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (candidateRel32 a b c d)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x75 :: 0x05 :: _ => some ⟨.jcc .ne 5, 2⟩
  | 0x49 :: 0xff :: 0xc4 :: _ => some ⟨.un .inc .q (.reg .r12), 3⟩
  | 0xeb :: 0xd7 :: _ => some ⟨.jmp (.rel (-41)), 2⟩
  | 0x4c :: 0x89 :: 0xe8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | 0xeb :: 0x02 :: _ => some ⟨.jmp (.rel 2), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none


theorem find_decode_observe (s : Cpu) (bytes : List UInt8) (inst : Instr)
    (decoded : Discv5.CandidateFind.X86_64.decode bytes = some inst) :
    observe s inst = Discv5.CandidateFind.X86_64.observe s inst := by
  change candidateDecode bytes = some inst at decoded
  unfold candidateDecode at decoded
  split at decoded <;> simp only [Option.some.injEq, reduceCtorEq] at decoded <;> subst inst <;> rfl

theorem equal_decode_observe (s : Cpu) (bytes : List UInt8) (inst : Instr)
    (decoded : Discv5.Model.ByteEqual.X86_64.decode bytes = some inst) :
    observe s inst = Discv5.CandidateFind.X86_64.observe s inst := by
  unfold Discv5.Model.ByteEqual.X86_64.decode at decoded
  split at decoded <;> simp only [Option.some.injEq, reduceCtorEq] at decoded <;> subst inst <;> rfl

theorem find_fetch_observe (base : Address) (s : Cpu) (inst : Instr)
    (fetched : Discv5.CandidateFind.X86_64.fetch (findPC base) s = some inst) :
    observe s inst = Discv5.CandidateFind.X86_64.observe s inst := by
  unfold Discv5.CandidateFind.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · split at fetched
    · exact find_decode_observe s _ inst fetched
    · contradiction
  · unfold Discv5.Model.ByteEqual.X86_64.fetch at fetched
    cases site : Discv5.Model.ByteEqual.X86_64.siteAt (s.rip - Discv5.CandidateFind.X86_64.target (findPC base)).toNat with
    | none =>
      rw [site] at fetched
      contradiction
    | some i =>
      rw [site] at fetched
      exact equal_decode_observe s _ inst fetched

theorem find_fetched_inside {a : Authority} {initial u : Cpu} {inst : Instr}
    (entry : Entry a initial)
    (fetched : Discv5.CandidateFind.X86_64.fetch (findPC initial.rip) u = some inst) :
    (⟨findPC initial.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩ : Region).Contains u.rip ∨
    (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region).Contains u.rip := by
  have ptr (base : Address) : base + BitVec.ofNat 64 (u.rip - base).toNat = u.rip := by
    rw [BitVec.ofNat_toNat]
    rw [BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  unfold Discv5.CandidateFind.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  next inside =>
    left
    have valid := entry.codeValid _ (by simp [code] : (⟨findPC initial.rip, Discv5.CandidateFind.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip)
    have h := Discv5.Bucket.X86_64.offset_in valid inside
    rw [ptr] at h
    exact h
  next outside =>
    right
    rw [find_target] at fetched
    unfold Discv5.Model.ByteEqual.X86_64.fetch at fetched
    cases site : Discv5.Model.ByteEqual.X86_64.siteAt (u.rip - equalPC initial.rip).toNat with
    | none => rw [site] at fetched; contradiction
    | some i =>
      have found := List.find?_some site
      have offset : Discv5.Model.ByteEqual.X86_64.offsets[i.val]! = (u.rip - equalPC initial.rip).toNat := by
        simpa [Discv5.Model.ByteEqual.X86_64.siteAt] using found
      have lengths : ∀ j : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[j.val]! < Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
      have valid := entry.codeValid _ (by simp [code] : (⟨equalPC initial.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩ : Region) ∈ code initial.rip)
      have h := Discv5.Bucket.X86_64.offset_in valid (i := (u.rip - equalPC initial.rip).toNat) (offset ▸ lengths i)
      rw [ptr] at h
      exact h

theorem inlineFindOuter {a : Authority} {initial s t : Cpu} {trace : List Access} {stop : Address}
    (entry : Entry a initial)
    (run : Discv5.CandidateFind.X86_64.Replay (findPC initial.rip) stop s trace t) :
    NativeTrace initial.rip (continuation initial) s trace t := by
  induction run with
  | done => exact .done _
  | @next current final inst xs live running fetched rest ih =>
    have outside : current.rip ≠ continuation initial := by
      intro hit
      rcases find_fetched_inside entry fetched with inFind | inEqual
      · exact entry.returnOutside _ (by simp [code]) (hit ▸ inFind)
      · exact entry.returnOutside _ (by simp [code]) (hit ▸ inEqual)
    rw [← find_fetch_observe _ _ _ fetched]
    exact .next outside live (by simp [nativeFetch, find_fetch_outside _ _ _ fetched, fetched]) ih

theorem inlineFind {base stop : Address} {s t : Cpu} {trace : List Access}
    (run : Discv5.CandidateFind.X86_64.Replay (findPC base) stop s trace t) :
    NativeTrace base stop s trace t :=
  liftFind (find_fetch_outside base) (find_fetch_observe base) run

end Discv5.CandidateInsert.X86_64
