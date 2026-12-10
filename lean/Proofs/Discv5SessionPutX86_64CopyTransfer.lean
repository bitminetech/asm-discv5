import Proofs.Discv5SessionPutX86_64Normalize
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

structure CopyEntrySame (a b : Cpu) : Prop where
  pc : b.rip = a.rip
  dst : b.regs.rdi = a.regs.rdi
  src : b.regs.rsi = a.regs.rsi
  length : b.regs.rdx = a.regs.rdx
  sp : b.regs.rsp = a.regs.rsp
  direction : b.flags.df = a.flags.df
  resume : Discv5.Copy.X86_64.continuation b = Discv5.Copy.X86_64.continuation a
  running : b.ms = none
  loaded : Discv5.Copy.X86_64.ImageLoaded b.rip b.mem

theorem copy_entry_transfer {g : Discv5.Copy.X86_64.Grants} {a b : Cpu}
    (entry : Discv5.Copy.X86_64.Entry g a) (same : CopyEntrySame a b) :
    Discv5.Copy.X86_64.Entry g b := by
  have code : Discv5.Copy.X86_64.code b = Discv5.Copy.X86_64.code a := by
    simp [Discv5.Copy.X86_64.code, same.pc]
  have src : Discv5.Copy.X86_64.source b = Discv5.Copy.X86_64.source a := by
    simp [Discv5.Copy.X86_64.source, same.src, same.length]
  have dst : Discv5.Copy.X86_64.destination b = Discv5.Copy.X86_64.destination a := by
    simp [Discv5.Copy.X86_64.destination, same.dst, same.length]
  have stack : Discv5.Copy.X86_64.stack b = Discv5.Copy.X86_64.stack a := by
    simp [Discv5.Copy.X86_64.stack, same.sp]
  refine ⟨same.loaded, same.running, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [same.direction] using entry.dfClear
  · simpa [code] using entry.codeValid
  · simpa [src] using entry.sourceValid
  · simpa [dst] using entry.destinationValid
  · simpa [stack] using entry.stackValid
  · simpa [src, dst] using entry.separate
  · simpa [code, dst] using entry.separateCode
  · simpa [stack, dst] using entry.separateStack
  · simpa [same.sp] using entry.stackAligned
  · simpa [same.resume] using entry.canonicalReturn
  · simpa [same.resume, code] using entry.externalReturn
  · simpa [same.resume] using entry.returnExecutable
  · simpa [code] using entry.codeGrant
  · simpa [src] using entry.sourceGrant
  · simpa [stack] using entry.stackGrant
  · simpa [dst] using entry.destinationGrant


theorem second_input_read_away (base : Address) (s : Cpu) (q : Address)
    (apart : ∀ j < 8, q ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    (secondCopyInput base s).mem.read q = s.mem.read q := by
  unfold secondCopyInput secondCopyReady
  simp only [Regs.set]
  rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  exact apart

theorem second_entry_from_original {base : Address} {g : Discv5.Copy.X86_64.Grants} {s u : Cpu}
    (entry : Discv5.Copy.X86_64.Entry g (secondCopyInput base s))
    (kept : Discv5.Copy.X86_64.kept u = Discv5.Copy.X86_64.kept (firstCopyInput base s))
    (sp : u.regs.rsp = s.regs.rsp) (live : u.ms = none)
    (frame : ∀ q, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains q →
      u.mem.read q = (firstCopyInput base s).mem.read q)
    (codeOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains
        (copyTarget base + BitVec.ofNat 64 i))
    (stackApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
      copyTarget base + BitVec.ofNat 64 i ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    Discv5.Copy.X86_64.Entry g (secondCopyInput base u) := by
  have regs := first_copy_final_kept base s u kept
  have dir := congrArg (fun x : Cpu => x.flags.df) kept
  have direction : u.flags.df = s.flags.df := by
    simpa [Discv5.Copy.X86_64.kept, firstCopyInput, firstCopyReady, Regs.set] using dir
  have sameLoaded : Discv5.Copy.X86_64.ImageLoaded (secondCopyInput base u).rip
      (secondCopyInput base u).mem := by
    change Discv5.Copy.X86_64.memoryImage (copyTarget base) (secondCopyInput base u).mem = _
    have prior := entry.loaded
    change Discv5.Copy.X86_64.memoryImage (copyTarget base) (secondCopyInput base s).mem = _ at prior
    rw [← prior]
    unfold Discv5.Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i member
    have bound : i < Discv5.Copy.Image.x86_64.length := by simpa using member
    let q := copyTarget base + BitVec.ofNat 64 i
    have qStack : ∀ j < 8, q ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j := by
      simpa [q] using stackApart i bound
    have qOutside : ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains q := by
      simpa [q] using codeOutside i bound
    have bytes : (secondCopyInput base u).mem.read q = (secondCopyInput base s).mem.read q := by
      rw [second_input_read_away base u q (by simpa [sp] using qStack)]
      rw [first_copy_final_read base s u q frame qOutside qStack]
      rw [second_input_read_away base s q qStack]
    exact congrArg UInt8.ofBitVec bytes
  apply copy_entry_transfer entry
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sameLoaded⟩
  · rfl
  · simp [secondCopyInput, secondCopyReady, Regs.set, regs.1]
  · simp [secondCopyInput, secondCopyReady, Regs.set, regs.2.2.1]
  · simp [secondCopyInput, secondCopyReady, Regs.set]
  · simp [secondCopyInput, secondCopyReady, Regs.set, sp]
  · simp [secondCopyInput, secondCopyReady, direction]
  · rw [second_copy_input_resume, second_copy_input_resume]
  · simpa [secondCopyInput, secondCopyReady] using live


theorem both_copies_from_original {base stop : Address} {s : Cpu}
    {firstGrants secondGrants : Discv5.Copy.X86_64.Grants}
    (code : LoopCode base stop) (cursor : Cursor base (29 : Site) s)
    (targetCanonical : canonical (copyTarget base) = true)
    (firstEntry : Discv5.Copy.X86_64.Entry firstGrants (firstCopyInput base s))
    (secondEntry : Discv5.Copy.X86_64.Entry secondGrants (secondCopyInput base s))
    (outside : ¬(Discv5.Copy.X86_64.code (firstCopyInput base s)).Contains stop)
    (parentFirstOutside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains (base + BitVec.ofNat 64 i))
    (parentSecondOutside : ∀ i < Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (secondCopyInput base s)).Contains (base + BitVec.ofNat 64 i))
    (parentCallApart : ∀ i < Image.x86_64.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j)
    (copyFirstOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
      ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains
        (copyTarget base + BitVec.ofNat 64 i))
    (copyCallApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
      copyTarget base + BitVec.ofNat 64 i ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    ∃ u t events firstTrace secondTrace, Replay base stop s events t ∧
      Discv5.Copy.X86_64.Completed (firstCopyInput base s) u firstTrace ∧
      Discv5.Copy.X86_64.Completed (secondCopyInput base u) t secondTrace ∧
      Cursor base (37 : Site) t ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.r15 = s.regs.r15 ∧
      Discv5.Copy.X86_64.readBytes u.mem (firstCopyInput base s).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (firstCopyInput base s).mem
          (firstCopyInput base s).regs.rsi 32) ∧
      Discv5.Copy.X86_64.readBytes t.mem (secondCopyInput base u).regs.rdi 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (secondCopyInput base u).mem
          (secondCopyInput base u).regs.rsi 32) ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains a →
        u.mem.read a = (firstCopyInput base s).mem.read a) ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination (secondCopyInput base u)).Contains a →
        t.mem.read a = (secondCopyInput base u).mem.read a) := by
  have firstFacts (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      Discv5.Copy.X86_64.kept u = Discv5.Copy.X86_64.kept (firstCopyInput base s) ∧
      u.regs.rsp = s.regs.rsp ∧ u.ms = none ∧
      (∀ q, ¬(Discv5.Copy.X86_64.destination (firstCopyInput base s)).Contains q →
        u.mem.read q = (firstCopyInput base s).mem.read q) := by
    have abi := X86_64.discv5_copy.equal.abi firstGrants _ u tr firstEntry done
    have safe := X86_64.discv5_copy.equal.memorySafety firstGrants _ u tr firstEntry done
    have stable := first_copy_final_kept base s u abi.1
    refine ⟨abi.1, ?_, ?_, safe.2⟩
    · simpa [firstCopyInput, firstCopyReady, Regs.set, BitVec.sub_add_cancel] using abi.2.1
    · simpa [cursor.live] using stable.2.2.2.2.2.2
  have secondActual (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      Discv5.Copy.X86_64.Entry secondGrants (secondCopyInput base u) := by
    obtain ⟨keep, sp, live, frame⟩ := firstFacts u tr done
    exact second_entry_from_original secondEntry keep sp live frame copyFirstOutside copyCallApart
  have dstEqual (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      Discv5.Copy.X86_64.destination (secondCopyInput base u) =
        Discv5.Copy.X86_64.destination (secondCopyInput base s) := by
    have keep := (firstFacts u tr done).1
    have reg := (first_copy_final_kept base s u keep).1
    simp [Discv5.Copy.X86_64.destination, secondCopyInput, secondCopyReady, Regs.set, reg]
  have secondCode (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      ∀ i < Image.x86_64.length, ¬(Discv5.Copy.X86_64.destination (secondCopyInput base u)).Contains
        (base + BitVec.ofNat 64 i) := by
    simpa [dstEqual u tr done] using parentSecondOutside
  have secondStop (u : Cpu) (tr : List Discv5.Copy.X86_64.Observation)
      (done : Discv5.Copy.X86_64.Completed (firstCopyInput base s) u tr) :
      ¬(Discv5.Copy.X86_64.code (secondCopyInput base u)).Contains stop := by
    simpa [Discv5.Copy.X86_64.code, firstCopyInput, secondCopyInput] using outside
  obtain ⟨u, t, events, firstTrace, secondTrace, run, done1, done2, pc, sp, r14, r12, r13, r15,
      live, ct, copied1, copied2, frame1, frame2⟩ :=
    both_copies code cursor targetCanonical firstEntry outside parentFirstOutside parentCallApart
      secondCode secondActual secondStop
  exact ⟨u, t, events, firstTrace, secondTrace, run, done1, done2, ct, sp, r14, r12, r13, r15, copied1, copied2, frame1, frame2⟩


def selectionProxy (base : Address) (s : Cpu) (selected : Address) : Cpu :=
  let original := findInput s
  {original with
    regs := (original.regs.set .rsp (original.regs.rsp + 8#64)).set .r14 selected
    rip := sitePC base (29 : Site)}

theorem first_input_read_away (base : Address) (s : Cpu) (q : Address)
    (apart : ∀ j < 8, q ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
    (firstCopyInput base s).mem.read q = s.mem.read q := by
  unfold firstCopyInput firstCopyReady
  simp only [Regs.set]
  rw [Mem.writeSize, Discv5.Bucket.X86_64.writeN_outside]
  exact apart

theorem first_entry_from_original {base : Address} {g : Discv5.Copy.X86_64.Grants}
    {s u t : Cpu} {selected : Address}
    (entry : Discv5.Copy.X86_64.Entry g (firstCopyInput base (selectionProxy base s selected)))
    (frame : Discv5.SessionFind.X86_64.Frame (findInput s) u.mem)
    (abi : Discv5.SessionFind.X86_64.ABI (findInput s) u)
    (memory : t.mem = u.mem) (kept : LoopKept u t) (chosen : t.regs.r14 = selected)
    (direction : t.flags.df = (findInput s).flags.df) (live : t.ms = none)
    (stackOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
      ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains (copyTarget base + BitVec.ofNat 64 i))
    (returnApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
      copyTarget base + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) :
    Discv5.Copy.X86_64.Entry g (firstCopyInput base t) := by
  have rsp : t.regs.rsp = (findInput s).regs.rsp + 8#64 := by
    exact kept.2.2.2.2.2.trans abi.2.1
  have rbx : t.regs.rbx = (findInput s).regs.rbx := kept.1.trans abi.2.2.1
  have df : t.flags.df = (selectionProxy base s selected).flags.df := by
    simpa [selectionProxy] using direction
  have stackT : t.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [rsp]; exact BitVec.add_sub_cancel _ _
  have stackP : (selectionProxy base s selected).regs.rsp - 8#64 = (findInput s).regs.rsp := by
    simp [selectionProxy, Regs.set, BitVec.add_sub_cancel]
  have image : Discv5.Copy.X86_64.ImageLoaded (firstCopyInput base t).rip
      (firstCopyInput base t).mem := by
    change Discv5.Copy.X86_64.memoryImage (copyTarget base) (firstCopyInput base t).mem = _
    have prior := entry.loaded
    change Discv5.Copy.X86_64.memoryImage (copyTarget base)
      (firstCopyInput base (selectionProxy base s selected)).mem = _ at prior
    rw [← prior]
    unfold Discv5.Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i member
    have bound : i < Discv5.Copy.Image.x86_64.length := by simpa using member
    let q := copyTarget base + BitVec.ofNat 64 i
    have qApart : ∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j := by
      simpa [q] using returnApart i bound
    have qFrame : ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q := by
      simpa [q] using stackOutside i bound
    have byte : (firstCopyInput base t).mem.read q =
        (firstCopyInput base (selectionProxy base s selected)).mem.read q := by
      rw [first_input_read_away base t q (by simpa [stackT] using qApart)]
      rw [memory, frame q qFrame]
      rw [first_input_read_away base (selectionProxy base s selected) q (by simpa [stackP] using qApart)]
      rfl
    exact congrArg UInt8.ofBitVec byte
  apply copy_entry_transfer entry
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, image⟩
  · rfl
  · simp [firstCopyInput, firstCopyReady, selectionProxy, Regs.set, chosen]
  · simp [firstCopyInput, firstCopyReady, selectionProxy, Regs.set, rbx]
  · simp [firstCopyInput, firstCopyReady, Regs.set]
  · simp [firstCopyInput, firstCopyReady, Regs.set, stackT, stackP]
  · simp [firstCopyInput, firstCopyReady, df]
  · rw [first_copy_input_resume, first_copy_input_resume]
  · simpa [firstCopyInput, firstCopyReady] using live

theorem second_entry_from_selection_original {base : Address} {g : Discv5.Copy.X86_64.Grants}
    {s u t : Cpu} {selected : Address}
    (entry : Discv5.Copy.X86_64.Entry g (secondCopyInput base (selectionProxy base s selected)))
    (frame : Discv5.SessionFind.X86_64.Frame (findInput s) u.mem)
    (abi : Discv5.SessionFind.X86_64.ABI (findInput s) u)
    (memory : t.mem = u.mem) (kept : LoopKept u t) (chosen : t.regs.r14 = selected)
    (direction : t.flags.df = (findInput s).flags.df) (live : t.ms = none)
    (stackOutside : ∀ i < Discv5.Copy.Image.x86_64.length,
      ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains (copyTarget base + BitVec.ofNat 64 i))
    (returnApart : ∀ i < Discv5.Copy.Image.x86_64.length, ∀ j < 8,
      copyTarget base + BitVec.ofNat 64 i ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j) :
    Discv5.Copy.X86_64.Entry g (secondCopyInput base t) := by
  have rsp : t.regs.rsp = (findInput s).regs.rsp + 8#64 := by
    exact kept.2.2.2.2.2.trans abi.2.1
  have rbp : t.regs.rbp = (findInput s).regs.rbp := kept.2.1.trans abi.2.2.2.1
  have df : t.flags.df = (selectionProxy base s selected).flags.df := by
    simpa [selectionProxy] using direction
  have stackT : t.regs.rsp - 8#64 = (findInput s).regs.rsp := by rw [rsp]; exact BitVec.add_sub_cancel _ _
  have stackP : (selectionProxy base s selected).regs.rsp - 8#64 = (findInput s).regs.rsp := by
    simp [selectionProxy, Regs.set, BitVec.add_sub_cancel]
  have image : Discv5.Copy.X86_64.ImageLoaded (secondCopyInput base t).rip
      (secondCopyInput base t).mem := by
    change Discv5.Copy.X86_64.memoryImage (copyTarget base) (secondCopyInput base t).mem = _
    have prior := entry.loaded
    change Discv5.Copy.X86_64.memoryImage (copyTarget base)
      (secondCopyInput base (selectionProxy base s selected)).mem = _ at prior
    rw [← prior]
    unfold Discv5.Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i member
    have bound : i < Discv5.Copy.Image.x86_64.length := by simpa using member
    let q := copyTarget base + BitVec.ofNat 64 i
    have qApart : ∀ j < 8, q ≠ (findInput s).regs.rsp + BitVec.ofNat 64 j := by
      simpa [q] using returnApart i bound
    have qFrame : ¬(Discv5.SessionFind.X86_64.stack (findInput s)).Contains q := by
      simpa [q] using stackOutside i bound
    have byte : (secondCopyInput base t).mem.read q =
        (secondCopyInput base (selectionProxy base s selected)).mem.read q := by
      rw [second_input_read_away base t q (by simpa [stackT] using qApart)]
      rw [memory, frame q qFrame]
      rw [second_input_read_away base (selectionProxy base s selected) q (by simpa [stackP] using qApart)]
      rfl
    exact congrArg UInt8.ofBitVec byte
  apply copy_entry_transfer entry
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, image⟩
  · rfl
  · simp [secondCopyInput, secondCopyReady, selectionProxy, Regs.set, chosen]
  · simp [secondCopyInput, secondCopyReady, selectionProxy, Regs.set, rbp]
  · simp [secondCopyInput, secondCopyReady, Regs.set]
  · simp [secondCopyInput, secondCopyReady, Regs.set, stackT, stackP]
  · simp [secondCopyInput, secondCopyReady, df]
  · rw [second_copy_input_resume, second_copy_input_resume]
  · simpa [secondCopyInput, secondCopyReady] using live


end Discv5.SessionPut.X86_64
