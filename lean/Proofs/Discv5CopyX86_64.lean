import Models.Discv5CopyX86_64
import Reference.Discv5Copy
import X86.Theorems

namespace Discv5.Copy.X86_64
open X86

theorem image_decode :
    offsets.map (fun offset => decode (Image.x86_64.drop offset)) = instructions.map some := by
  decide +kernel

private theorem applies : repApplies .rep .movs = true := rfl

theorem iteration (s : Cpu) (live : s.ms = none) (forward : s.flags.df = false)
    (positive : s.regs.rcx ≠ 0) :
    step copyBytes s =
      {s with
        regs := {s.regs with rcx := s.regs.rcx - 1, rdi := s.regs.rdi + 1, rsi := s.regs.rsi + 1}
        mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)} := by
  simp [copyBytes, step, Cpu.stopped, live, Op.lockIllegal, applies, RepPrefix.terminates,
    Regs.get, Regs.set, Cpu.readMem, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
    stringIter, Value.writeView, Size.bytes, Mem.readSize, Mem.readN,
    Mem.writeSize, Mem.writeN, forward]
  exact positive

theorem iterationExit (s : Cpu) (live : s.ms = none) (zero : s.regs.rcx = 0) :
    step copyBytes s = {s with rip := s.rip + 2} := by
  simp [copyBytes, step, Cpu.stopped, live, Op.lockIllegal, applies, Regs.get, Cpu.setRip, zero]

private theorem fetchSite (s : Cpu) (base : Val) (site : Fin 4) (loaded : ImageLoaded base s.mem)
    (rip : s.rip = base + BitVec.ofNat 64 offsets[site.val]!) :
    fetch base s = some instructions[site.val]! := by
  have fit : ∀ k : Fin 4, offsets[k.val]! < 2 ^ 64 := by decide +kernel
  have member : ∀ k : Fin 4, offsets[k.val]! ∈ offsets := by decide +kernel
  have decodes : ∀ k : Fin 4, decode (Image.x86_64.drop offsets[k.val]!) = some instructions[k.val]! := by
    decide +kernel
  have delta : (s.rip - base).toNat = offsets[site.val]! := by
    rw [rip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (fit site)
  unfold ImageLoaded at loaded
  simp only [fetch, delta, if_pos (member site), loaded]
  exact decodes site

theorem Retires.append {base returnPC : Val} {s t u : Cpu} {a b : List Observation}
    (first : Retires base returnPC s a t) (second : Retires base returnPC t b u) :
    Retires base returnPC s (a ++ b) u := by
  induction first with
  | done => exact second
  | next running inside instruction _ ih => exact .next running inside instruction (ih second)

theorem Retires.prefix {base stop : Val} {s t u : Cpu} {full head : List Observation}
    (complete : Retires base stop s full t) (returned : t.rip = stop)
    (partialRun : Retires base stop s head u) :
    ∃ tail, full = head ++ tail ∧ Retires base stop u tail t := by
  induction complete generalizing u head with
  | done =>
    cases partialRun with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ before _ _ => exact False.elim (before returned)
  | next live before decoded rest ih =>
    cases partialRun with
    | done => exact ⟨_, rfl, .next live before decoded rest⟩
    | next _ _ otherDecoded otherRest =>
      cases Option.some.inj (decoded.symm.trans otherDecoded)
      obtain ⟨tail, h, suffix⟩ := ih returned otherRest
      exact ⟨tail, congrArg (List.cons _) h, suffix⟩

theorem Retires.unique {base stop : Val} {s t u : Cpu} {a b : List Observation}
    (left : Retires base stop s a t) (right : Retires base stop s b u)
    (first : t.rip = stop) (second : u.rip = stop) :
    t = u ∧ a = b := by
  obtain ⟨tail, h, suffix⟩ := left.prefix first right
  cases suffix with
  | done => exact ⟨rfl, by simpa using h⟩
  | next _ before _ _ => exact False.elim (before second)

theorem decode_member {bytes : List UInt8} {i : Instr} (decoded : decode bytes = some i) :
    i ∈ instructions := by
  unfold decode at decoded
  split at decoded
  all_goals simp_all [instructions]

private theorem patch_keeps_image (base addr : Val) (memory : Mem) (byte : BitVec 8)
    (separate : ∀ j < Image.x86_64.length, base + BitVec.ofNat 64 j ≠ addr)
    (loaded : ImageLoaded base memory) :
    ImageLoaded base (memory.write addr byte) := by
  unfold ImageLoaded memoryImage at loaded ⊢
  rw [← loaded]
  apply List.map_congr_left
  intro j member
  rw [Mem.read_write_ne _ _ _ _ (separate j (List.mem_range.mp member))]


private theorem offset_next (base : Val) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (1 + i) := by
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

private theorem readBytes_frame (m : Mem) (dst src : Val) (b : BitVec 8) (n : Nat)
    (outside : ∀ i, i < n → src + BitVec.ofNat 64 i ≠ dst) :
    readBytes (m.write dst b) src n = readBytes m src n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    have head : src ≠ dst := by simpa using outside 0 (by omega)
    have tail (i : Nat) (inside : i < n) : src + 1#64 + BitVec.ofNat 64 i ≠ dst := by
      rw [offset_next]
      exact outside (1 + i) (by omega)
    unfold readBytes
    rw [Mem.read_write_ne _ _ _ _ head]
    exact congrArg (fun bytes => m.read src :: bytes) (ih (src + 1#64) tail)

private theorem repeatTrace_succ (base dst src : Val) (n : Nat) :
    copyTrace base dst src (n + 1) =
      ⟨base + 3, 2, some (src, 1), some dst⟩ :: copyTrace base (dst + 1) (src + 1) n := by
  rw [copyTrace, copyTrace, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp
  intro i _
  simp [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]

private theorem repeat_copy (base returnPC : Val) (s : Cpu) (n : Nat) (bound : n < 2 ^ 64)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (forward : s.flags.df = false)
    (rip : s.rip = base + 3) (inside : returnPC ≠ base + 3) (count : s.regs.rcx = BitVec.ofNat 64 n)
    (protectCode : ∀ i < n, ∀ j < Image.x86_64.length,
      base + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i)
    (separate : ∀ i < n, ∀ j < n,
      s.regs.rsi + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i) :
    Retires base returnPC s (copyTrace base s.regs.rdi s.regs.rsi n)
      {s with
        regs := {s.regs with
          rdi := s.regs.rdi + BitVec.ofNat 64 n
          rsi := s.regs.rsi + BitVec.ofNat 64 n
          rcx := 0}
        mem := writeBytes s.mem s.regs.rdi (readBytes s.mem s.regs.rsi n)} := by
  induction n generalizing s with
  | zero =>
    have zeroCount : s.regs.rcx = 0 := count
    simpa [copyTrace, readBytes, writeBytes, ← zeroCount] using (Retires.done (base := base) (returnPC := returnPC) s)
  | succ n ih =>
    have nonzero : s.regs.rcx ≠ 0 := by
      intro h
      have natEq := congrArg BitVec.toNat (count.symm.trans h)
      change (n + 1) % 2 ^ 64 = 0 at natEq
      rw [Nat.mod_eq_of_lt bound] at natEq
      omega
    let next : Cpu := {s with
      regs := {s.regs with rcx := s.regs.rcx - 1, rdi := s.regs.rdi + 1, rsi := s.regs.rsi + 1}
      mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)}
    have loadedNext : ImageLoaded base next.mem :=
      patch_keeps_image base s.regs.rdi s.mem _ (by
        intro j hj
        simpa using protectCode 0 (by omega) j hj) loaded
    have countNext : next.regs.rcx = BitVec.ofNat 64 n := by
      change s.regs.rcx - 1 = BitVec.ofNat 64 n
      rw [count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have codeNext : ∀ i < n, ∀ j < Image.x86_64.length,
        base + BitVec.ofNat 64 j ≠ next.regs.rdi + BitVec.ofNat 64 i := by
      intro i hi j hj
      change base + BitVec.ofNat 64 j ≠ s.regs.rdi + 1#64 + BitVec.ofNat 64 i
      rw [offset_next]
      exact protectCode (1+i) (by omega) j hj
    have separateNext : ∀ i < n, ∀ j < n,
        next.regs.rsi + BitVec.ofNat 64 j ≠ next.regs.rdi + BitVec.ofNat 64 i := by
      intro i hi j hj
      change s.regs.rsi + 1#64 + BitVec.ofNat 64 j ≠ s.regs.rdi + 1#64 + BitVec.ofNat 64 i
      rw [offset_next, offset_next]
      exact separate (1+i) (by omega) (1+j) (by omega)
    have rest := ih next (by omega) loadedNext live forward rip countNext codeNext separateNext
    have fetched : fetch base s = some copyBytes := fetchSite s base 1 loaded rip
    have result : Retires base returnPC s (observe s copyBytes :: copyTrace base next.regs.rdi next.regs.rsi n)
        {next with
          regs := {next.regs with
            rdi := next.regs.rdi + BitVec.ofNat 64 n
            rsi := next.regs.rsi + BitVec.ofNat 64 n
            rcx := 0}
          mem := writeBytes next.mem next.regs.rdi (readBytes next.mem next.regs.rsi n)} :=
      .next live (fun h => inside (h.symm.trans rip)) fetched (iteration s live forward nonzero ▸ rest)
    have trace : observe s copyBytes = ⟨base + 3, 2, some (s.regs.rsi, 1), some s.regs.rdi⟩ := by
      simp only [observe, copyBytes, rip, if_neg nonzero]
    have unchanged : readBytes next.mem next.regs.rsi n = readBytes s.mem next.regs.rsi n := by
      apply readBytes_frame
      intro i h
      change s.regs.rsi + 1#64 + BitVec.ofNat 64 i ≠ s.regs.rdi
      rw [offset_next]
      simpa using separate 0 (by omega) (1+i) (by omega)
    rw [trace, unchanged] at result
    rw [repeatTrace_succ]
    simpa [next, readBytes, writeBytes, BitVec.ofNat_add, BitVec.add_assoc,
      BitVec.add_comm 1#64] using result

theorem readBytes_length (m : Mem) (src : Val) (n : Nat) :
    (readBytes m src n).length = n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

theorem writeBytes_frame (m : Mem) (dst addr : Val) (bytes : List (BitVec 8))
    (outside : ∀ i, i < bytes.length → addr ≠ dst + BitVec.ofNat 64 i) :
    (writeBytes m dst bytes).read addr = m.read addr := by
  induction bytes generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    have first : addr ≠ dst := by simpa using outside 0 (by simp)
    have tail (i : Nat) (h : i < rest.length) : addr ≠ dst + 1#64 + BitVec.ofNat 64 i := by
      rw [offset_next]
      exact outside (1+i) (by simp; omega)
    exact (ih _ _ tail).trans (Mem.read_write_ne _ _ _ _ first)

private theorem writeBytes_keeps_image {base dst : Val} {m : Mem} {bytes : List (BitVec 8)}
    (loaded : ImageLoaded base m)
    (separate : ∀ i < bytes.length, ∀ j < Image.x86_64.length,
      base + BitVec.ofNat 64 j ≠ dst + BitVec.ofNat 64 i) :
    ImageLoaded base (writeBytes m dst bytes) := by
  unfold ImageLoaded memoryImage at loaded ⊢
  rw [← loaded]
  apply List.map_congr_left
  intro i member
  rw [writeBytes_frame _ _ _ _ (fun j valid => separate j valid i (List.mem_range.mp member))]

private theorem counter_eq (s : Cpu) (live : s.ms = none) :
    step loadCounter s = {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip + 3} := by
  rw [loadCounter, step_mov_reg_reg .q .rcx .rdx live]
  simp [Cpu.getReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]
  exact BitVec.and_allOnes

private theorem result_eq (s : Cpu) (live : s.ms = none) :
    step setResult s = {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip + 3} := by
  rw [setResult, step_mov_reg_reg .q .rax .rdi live]
  simp [Cpu.getReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]
  exact BitVec.and_allOnes

private theorem return_eq (s : Cpu) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ret s = {s with
      regs := {s.regs with rsp := s.regs.rsp + 8}
      rip := s.mem.readSize .q s.regs.rsp} := by
  have target : canonical (s.readMem .q (s.regs.get .rsp)) = true := link
  rw [ret, step_ret_taken live target]
  simp [Cpu.setReg, Regs.get, Regs.set, Value.writeView, Cpu.readMem]

def afterCall (s : Cpu) : Cpu :=
  { s with
    regs := {s.regs with
      rax := s.regs.rdi + s.regs.rdx
      rcx := 0
      rdi := s.regs.rdi + s.regs.rdx
      rsi := s.regs.rsi + s.regs.rdx
      rsp := s.regs.rsp + 8}
    rip := s.mem.readSize .q s.regs.rsp
    mem := writeBytes s.mem s.regs.rdi (readBytes s.mem s.regs.rsi s.regs.rdx.toNat) }

private theorem oneStep {base stop : Val} (s : Cpu) (i : Instr)
    (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i) :
    Retires base stop s [observe s i] (step i s) :=
  .next live inside fetched (.done _)

theorem replay (s : Cpu) (live : s.ms = none) (direction : s.flags.df = false)
    (loaded : ImageLoaded s.rip s.mem)
    (canonicalLink : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (outside : ∀ offset ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ s.rip + BitVec.ofNat 64 offset)
    (codeSeparation : ∀ i < s.regs.rdx.toNat, ∀ j < Image.x86_64.length,
      s.rip + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i)
    (stackSeparation : ∀ i < s.regs.rdx.toNat, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i)
    (bufferSeparation : ∀ i < s.regs.rdx.toNat, ∀ j < s.regs.rdx.toNat,
      s.regs.rsi + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i) :
    Retires s.rip (s.mem.readSize .q s.regs.rsp) s
      (callTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp s.regs.rdx.toNat) (afterCall s) := by
  let stop := s.mem.readSize .q s.regs.rsp
  let n := s.regs.rdx.toNat
  let started := {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip + 3}
  let repeated : Cpu := {started with
    regs := {started.regs with
      rdi := s.regs.rdi + BitVec.ofNat 64 n
      rsi := s.regs.rsi + BitVec.ofNat 64 n
      rcx := 0}
    mem := writeBytes s.mem s.regs.rdi (readBytes s.mem s.regs.rsi n)}
  let cleared : Cpu := {repeated with rip := s.rip + 5}
  let moved : Cpu := {cleared with regs := {cleared.regs with rax := repeated.regs.rdi}, rip := s.rip + 8}
  have h0 : stop ≠ s.rip := by simpa using outside 0 (by decide +kernel)
  have h3 : stop ≠ s.rip + 3 := outside 3 (by decide +kernel)
  have h5 : stop ≠ s.rip + 5 := outside 5 (by decide +kernel)
  have h8 : stop ≠ s.rip + 8 := outside 8 (by decide +kernel)
  have initFetch : fetch s.rip s = some loadCounter := fetchSite s s.rip 0 loaded (by simp [offsets])
  have head := oneStep (stop := stop) s loadCounter live (fun e => h0 e.symm) initFetch
  have moves : step loadCounter s = started := counter_eq s live
  rw [moves] at head
  have nStarted : started.regs.rcx = BitVec.ofNat 64 n := (BitVec.ofNat_toNat 64 s.regs.rdx).symm
  have copies : Retires s.rip stop started (copyTrace s.rip s.regs.rdi s.regs.rsi n) repeated :=
    repeat_copy s.rip stop started n s.regs.rdx.isLt loaded live direction rfl h3 nStarted
      codeSeparation bufferSeparation
  have codeAfter : ImageLoaded s.rip repeated.mem :=
    writeBytes_keeps_image loaded (by simpa only [readBytes_length] using codeSeparation)
  have returnAfter : moved.mem.readSize .q moved.regs.rsp = stop := by
    apply Mem.readN_congr
    exact fun j hj => writeBytes_frame _ _ _ _
      (fun i hi => stackSeparation i (by simp only [readBytes_length] at hi; exact hi) j hj)
  have fRep : fetch s.rip repeated = some copyBytes := fetchSite repeated s.rip 1 codeAfter rfl
  have fMov : fetch s.rip cleared = some setResult := fetchSite cleared s.rip 2 codeAfter rfl
  have fRet : fetch s.rip moved = some ret := fetchSite moved s.rip 3 codeAfter rfl
  have repExit : step copyBytes repeated = cleared := by
    rw [iterationExit repeated live rfl]
    simp [cleared, repeated, started, BitVec.add_assoc]
  have movResult : step setResult cleared = moved := by
    rw [result_eq cleared live]
    simp [moved, cleared, BitVec.add_assoc]
  have retResult : step ret moved = afterCall s := by
    rw [return_eq moved live (returnAfter.symm ▸ canonicalLink), returnAfter]
    simp [afterCall, moved, cleared, repeated, started, n, BitVec.ofNat_toNat, stop]
  have ending : Retires s.rip stop repeated
      [⟨s.rip + 3, 2, none, none⟩, ⟨s.rip + 5, 3, none, none⟩,
       ⟨s.rip + 8, 1, some (s.regs.rsp, 8), none⟩] (afterCall s) := by
    have one := oneStep (stop := stop) repeated copyBytes live (fun e => h3 e.symm) fRep
    have two := oneStep (stop := stop) cleared setResult live (fun e => h5 e.symm) fMov
    have three := oneStep (stop := stop) moved ret live (fun e => h8 e.symm) fRet
    rw [repExit] at one
    rw [movResult] at two
    rw [retResult] at three
    exact one.append (two.append three)
  exact head.append (copies.append ending)

end Discv5.Copy.X86_64
