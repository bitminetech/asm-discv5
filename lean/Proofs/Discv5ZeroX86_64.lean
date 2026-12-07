import Models.Discv5ZeroX86_64
import Reference.Discv5Zero
import X86.Theorems

namespace Discv5.Zero.X86_64

open X86

set_option maxHeartbeats 2000000

theorem image_decode :
    offsets.map (fun offset => decode (image.drop offset)) = instructions.map some := by
  decide +kernel

theorem callTrace_length (base dst stack : Val) (n : Nat) :
    (callTrace base dst stack n).length = n + 5 := by
  simp [callTrace, writeTrace]

private theorem applies : repApplies .rep .stos = true := rfl

theorem iteration (s : Cpu) (live : s.ms = none) (forward : s.flags.df = false)
    (zero : s.regs.rax = 0) (positive : s.regs.rcx ≠ 0) :
    step zeroBytes s =
      {s with
        regs := {s.regs with rcx := s.regs.rcx - 1, rdi := s.regs.rdi + 1}
        mem := s.mem.write s.regs.rdi 0} := by
  simp [zeroBytes, step, Cpu.stopped, live, Op.lockIllegal, applies, RepPrefix.terminates,
    Regs.get, Regs.set, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
    stringIter, Value.writeView, Value.trunc, Size.mask, Size.bytes, Mem.writeSize, Mem.writeN,
    zero, forward]
  exact positive

theorem iterationExit (s : Cpu) (live : s.ms = none) (zero : s.regs.rcx = 0) :
    step zeroBytes s = {s with rip := s.rip + 2} := by
  simp [zeroBytes, step, Cpu.stopped, live, Op.lockIllegal, applies, Regs.get, Cpu.setRip, zero]

theorem fillReference (m : Mem) (dst address : Val) (n : Nat) (valid : dst.toNat + n ≤ 2 ^ 64) :
    (fill m dst n).read address = Zero.reference m.read dst n address := by
  induction n generalizing m dst with
  | zero =>
    have outside : ¬(dst.toNat ≤ address.toNat ∧ address.toNat < dst.toNat + 0) := by omega
    simp only [fill, Zero.reference, if_neg outside]
  | succ n ih =>
    by_cases empty : n = 0
    · subst n
      by_cases head : address = dst
      · subst address
        simp [fill, Zero.reference]
      · have unequal : address.toNat ≠ dst.toNat := fun h => head (BitVec.eq_of_toNat_eq h)
        have outside : ¬(dst.toNat ≤ address.toNat ∧ address.toNat < dst.toNat + 1) := by omega
        simp [fill, Zero.reference, outside, Mem.read_write_ne, head]
    · have next : (dst + 1).toNat = dst.toNat + 1 := by
        rw [BitVec.toNat_add]
        change (dst.toNat + 1) % 2 ^ 64 = dst.toNat + 1
        exact Nat.mod_eq_of_lt (by omega)
      rw [fill, ih (m.write dst 0) (dst + 1) (by omega)]
      unfold Zero.reference
      rw [next]
      by_cases head : address = dst
      · subst address
        have here : dst.toNat ≤ dst.toNat ∧ dst.toNat < dst.toNat + (n + 1) := by omega
        simp [here]
      · have unequal : address.toNat ≠ dst.toNat := fun h => head (BitVec.eq_of_toNat_eq h)
        have same : (dst.toNat + 1 ≤ address.toNat ∧ address.toNat < dst.toNat + 1 + n) ↔
            (dst.toNat ≤ address.toNat ∧ address.toNat < dst.toNat + (n + 1)) := by omega
        simp only [same, Mem.read_write_ne m dst address 0 head]

private theorem fetchSite (s : Cpu) (base : Val) (site : Fin 5) (loaded : ImageLoaded base s.mem)
    (rip : s.rip = base + BitVec.ofNat 64 offsets[site.val]!) :
    fetch base s = some instructions[site.val]! := by
  have fit : ∀ k : Fin 5, offsets[k.val]! < 2 ^ 64 := by decide +kernel
  have member : ∀ k : Fin 5, offsets[k.val]! ∈ offsets := by decide +kernel
  have decodes : ∀ k : Fin 5, decode (image.drop offsets[k.val]!) = some instructions[k.val]! := by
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

private theorem decode_member {bytes : List UInt8} {i : Instr} (decoded : decode bytes = some i) :
    i ∈ instructions := by
  unfold decode at decoded
  split at decoded
  all_goals simp_all [instructions]

private theorem outside_step {s : Cpu} {i : Instr} {a : Val}
    (live : s.ms = none) (member : i ∈ instructions) (outside : (observe s i).write ≠ some a) :
    (step i s).mem.read a = s.mem.read a := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · rw [loadCounter, step_mov_reg_reg .q .rcx .rsi live]
  · rw [clear, step_xor_reg_reg .d .rax .rax live]
  · by_cases zero : s.regs.rcx = 0
    · rw [iterationExit s live zero]
    · have written : (observe s zeroBytes).write = some s.regs.rdi := by
        simp only [observe, zeroBytes]
        rw [if_neg zero]
      have disjoint : a ≠ s.regs.rdi := by
        intro h
        exact outside (written.trans (congrArg some h.symm))
      have nonempty : (s.regs.rcx == 0#64) = false := by simpa using zero
      simp [zeroBytes, step, Cpu.stopped, live, Op.lockIllegal, applies, nonempty, RepPrefix.terminates,
        stringIter, Cpu.getReg, Cpu.writeMem, Cpu.setReg, Cpu.setRip, Mem.writeSize, Mem.writeN,
        Size.bytes, Regs.get, Mem.read_write_ne, disjoint]
  · rw [setResult, step_mov_reg_reg .q .rax .rdi live]
  · by_cases link : canonical (s.readMem .q (s.regs.get .rsp)) = true
    · rw [ret, step_ret_taken live link]
      rfl
    · simp only [Cpu.readMem] at link
      simp [ret, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, link, Cpu.halt]

theorem Retires.outside_preserved {base stop : Val} {s t : Cpu} {trace : List Observation}
    (run : Retires base stop s trace t) (a : Val) (outside : ∀ e ∈ trace, e.write ≠ some a) :
    t.mem.read a = s.mem.read a := by
  induction run with
  | done => rfl
  | next live _ fetched _ ih =>
    simp only [fetch] at fetched
    split at fetched
    · have member := decode_member fetched
      rw [ih (fun e mem => outside e (List.mem_cons_of_mem _ mem))]
      exact outside_step live member (outside _ (List.mem_cons_self ..))
    · contradiction

private theorem writeTrace_succ (base dst : Val) (n : Nat) :
    writeTrace base dst (n + 1) =
      ⟨base + 5, 2, none, some dst⟩ :: writeTrace base (dst + 1) n := by
  rw [writeTrace, writeTrace, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp
  intro i _
  simp [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]

private theorem patch_keeps_image (base addr : Val) (memory : Mem)
    (separate : ∀ j < image.length, base + BitVec.ofNat 64 j ≠ addr)
    (loaded : ImageLoaded base memory) :
    ImageLoaded base (memory.write addr 0) := by
  unfold ImageLoaded memoryImage at loaded ⊢
  rw [← loaded]
  apply List.map_congr_left
  intro j member
  rw [Mem.read_write_ne _ _ _ _ (separate j (List.mem_range.mp member))]

/-- Each counted repeat step fetches the resident instruction and writes one
byte. The zero-count exit is the following, separate model step. -/
theorem repeat_writes (base returnPC : Val) (s : Cpu) (n : Nat) (bound : n < 2 ^ 64)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (forward : s.flags.df = false) (zero : s.regs.rax = 0)
    (rip : s.rip = base + 5) (inside : returnPC ≠ base + 5)
    (count : s.regs.rcx = BitVec.ofNat 64 n)
    (separation : ∀ i < n, ∀ j < image.length,
      base + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i) :
    Retires base returnPC s (writeTrace base s.regs.rdi n)
      {s with regs := {s.regs with rdi := s.regs.rdi + BitVec.ofNat 64 n, rcx := 0},
              mem := fill s.mem s.regs.rdi n} := by
  induction n generalizing s with
  | zero =>
    have zeroCount : s.regs.rcx = 0 := count
    simpa [writeTrace, fill, ← zeroCount] using (Retires.done (base := base) (returnPC := returnPC) s)
  | succ n ih =>
    have nonzero : s.regs.rcx ≠ 0 := by
      intro h
      have natEq := congrArg BitVec.toNat (count.symm.trans h)
      change (n + 1) % 2 ^ 64 = 0 at natEq
      rw [Nat.mod_eq_of_lt bound] at natEq
      omega
    let next : Cpu := {s with
      regs := {s.regs with rcx := s.regs.rcx - 1, rdi := s.regs.rdi + 1}
      mem := s.mem.write s.regs.rdi 0}
    have loadedNext : ImageLoaded base next.mem :=
      patch_keeps_image base s.regs.rdi s.mem (by
        intro j hj
        simpa using separation 0 (by omega) j hj) loaded
    have countNext : next.regs.rcx = BitVec.ofNat 64 n := by
      change s.regs.rcx - 1 = BitVec.ofNat 64 n
      rw [count, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have separationNext : ∀ i < n, ∀ j < image.length,
        base + BitVec.ofNat 64 j ≠ next.regs.rdi + BitVec.ofNat 64 i := by
      intro i hi j hj
      have h := separation (i + 1) (by omega) j hj
      change base + BitVec.ofNat 64 j ≠ s.regs.rdi + 1 + BitVec.ofNat 64 i
      simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using h
    have rest := ih next (by omega) loadedNext live forward zero rip countNext separationNext
    have fetched : fetch base s = some zeroBytes := fetchSite s base 2 loaded rip
    have result : Retires base returnPC s (observe s zeroBytes :: writeTrace base next.regs.rdi n)
        {next with regs := {next.regs with rdi := next.regs.rdi + BitVec.ofNat 64 n, rcx := 0},
                   mem := fill next.mem next.regs.rdi n} :=
      .next live (fun h => inside (h.symm.trans rip)) fetched (iteration s live forward zero nonzero ▸ rest)
    have event : observe s zeroBytes = ⟨base + 5, 2, none, some s.regs.rdi⟩ := by
      simp only [observe, zeroBytes, rip]
      rw [if_neg nonzero]
    rw [writeTrace_succ]
    rw [event] at result
    simpa [next, fill, BitVec.ofNat_add,
      BitVec.add_assoc, BitVec.add_comm 1#64] using result

theorem fill_preserves {m : Mem} {dst a : Val} {n : Nat}
    (disjoint : ∀ i < n, a ≠ dst + BitVec.ofNat 64 i) :
    (fill m dst n).read a = m.read a := by
  induction n generalizing m dst with
  | zero => rfl
  | succ n ih =>
    rw [fill, ih]
    · apply Mem.read_write_ne
      simpa using disjoint 0 (by omega)
    · intro i hi
      simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64] using disjoint (i + 1) (by omega)

private theorem fill_keeps_image {base dst : Val} {m : Mem} {n : Nat}
    (loaded : ImageLoaded base m)
    (disjoint : ∀ i < n, ∀ j < image.length, base + BitVec.ofNat 64 j ≠ dst + BitVec.ofNat 64 i) :
    ImageLoaded base (fill m dst n) := by
  unfold ImageLoaded memoryImage at loaded ⊢
  rw [← loaded]
  apply List.map_congr_left
  intro j member
  rw [fill_preserves (fun i hi => disjoint i hi j (List.mem_range.mp member))]

private theorem counter_eq (s : Cpu) (live : s.ms = none) :
    step loadCounter s = {s with regs := {s.regs with rcx := s.regs.rsi}, rip := s.rip + 3} := by
  rw [loadCounter, step_mov_reg_reg .q .rcx .rsi live]
  simp [Cpu.getReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]
  exact BitVec.and_allOnes

private theorem clear_eq (s : Cpu) (live : s.ms = none) :
    step clear s = {s with
      regs := {s.regs with rax := 0}
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 2} := by
  rw [clear, step_xor_reg_reg .d .rax .rax live]
  simp [Regs.set, Value.writeView, Value.trunc, Size.mask]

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

private def afterSetup (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 0, rcx := s.regs.rsi},
          flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
          oracle := {s.oracle with cursor := s.oracle.cursor + 1},
          rip := s.rip + 5}

def afterCall (s : Cpu) : Cpu :=
  let n := s.regs.rsi.toNat
  let finish := afterSetup s
  let limit := returnPointer s.regs.rdi n
  {finish with
    regs := {s.regs with rax := limit, rcx := 0, rdi := limit, rsp := s.regs.rsp + 8}
    rip := s.mem.readSize .q s.regs.rsp
    mem := fill s.mem s.regs.rdi n}

private theorem oneStep {base stop : Val} (s : Cpu) (i : Instr)
    (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i) :
    Retires base stop s [observe s i] (step i s) :=
  .next live inside fetched (.done _)

private theorem setupRun (s : Cpu) (stop : Val) (live : s.ms = none)
    (loaded : ImageLoaded s.rip s.mem) (h0 : stop ≠ s.rip) (h3 : stop ≠ s.rip + 3) :
    Retires s.rip stop s [⟨s.rip, 3, none, none⟩, ⟨s.rip + 3, 2, none, none⟩] (afterSetup s) := by
  let counted := {s with regs := {s.regs with rcx := s.regs.rsi}, rip := s.rip + 3}
  have fetched₀ : fetch s.rip s = some loadCounter := fetchSite s s.rip 0 loaded (by simp [offsets])
  have fetched₁ : fetch s.rip counted = some clear := fetchSite counted s.rip 1 loaded rfl
  have first : step loadCounter s = counted := counter_eq s live
  have second : step clear counted = afterSetup s := by
    rw [clear_eq counted live]
    simp [afterSetup, counted, BitVec.add_assoc]
  have one := oneStep (stop := stop) s loadCounter live (fun e => h0 e.symm) fetched₀
  have two := oneStep (stop := stop) counted clear live (fun e => h3 e.symm) fetched₁
  rw [first] at one
  rw [second] at two
  exact one.append two

theorem replay (s : Cpu) (live : s.ms = none) (direction : s.flags.df = false)
    (loaded : ImageLoaded s.rip s.mem)
    (canonicalLink : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (outside : ∀ offset ∈ offsets, s.mem.readSize .q s.regs.rsp ≠ s.rip + BitVec.ofNat 64 offset)
    (codeSeparation : ∀ i < s.regs.rsi.toNat, ∀ j < image.length,
      s.rip + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i)
    (stackSeparation : ∀ i < s.regs.rsi.toNat, ∀ j < 8,
      s.regs.rsp + BitVec.ofNat 64 j ≠ s.regs.rdi + BitVec.ofNat 64 i) :
    Retires s.rip (s.mem.readSize .q s.regs.rsp) s
      (callTrace s.rip s.regs.rdi s.regs.rsp s.regs.rsi.toNat) (afterCall s) := by
  let stop := s.mem.readSize .q s.regs.rsp
  let count := s.regs.rsi.toNat
  let started := afterSetup s
  let repeated : Cpu :=
    {started with regs := {started.regs with rdi := s.regs.rdi + BitVec.ofNat 64 count, rcx := 0},
                  mem := fill s.mem s.regs.rdi count}
  let cleared : Cpu := {repeated with rip := s.rip + 7}
  let moved : Cpu := {cleared with regs := {cleared.regs with rax := repeated.regs.rdi}, rip := s.rip + 10}
  have h0 : stop ≠ s.rip := by simpa using outside 0 (by decide +kernel)
  have h3 : stop ≠ s.rip + 3 := outside 3 (by decide +kernel)
  have h5 : stop ≠ s.rip + 5 := outside 5 (by decide +kernel)
  have h7 : stop ≠ s.rip + 7 := outside 7 (by decide +kernel)
  have h10 : stop ≠ s.rip + 10 := outside 10 (by decide +kernel)
  have hStarted : started.flags.df = false := direction
  have nStarted : started.regs.rcx = BitVec.ofNat 64 count := (BitVec.ofNat_toNat 64 s.regs.rsi).symm
  have head := setupRun s stop live loaded h0 h3
  have writes : Retires s.rip stop started (writeTrace s.rip s.regs.rdi count) repeated :=
    repeat_writes s.rip stop started count s.regs.rsi.isLt loaded live hStarted rfl rfl h5 nStarted codeSeparation
  have codeAfter : ImageLoaded s.rip repeated.mem := fill_keeps_image loaded codeSeparation
  have returnAfter : moved.mem.readSize .q moved.regs.rsp = stop := by
    apply Mem.readN_congr
    exact fun j hj => fill_preserves (fun i hi => stackSeparation i hi j hj)
  have fRep : fetch s.rip repeated = some zeroBytes := fetchSite repeated s.rip 2 codeAfter rfl
  have fMov : fetch s.rip cleared = some setResult := fetchSite cleared s.rip 3 codeAfter rfl
  have fRet : fetch s.rip moved = some ret := fetchSite moved s.rip 4 codeAfter rfl
  have repExit : step zeroBytes repeated = cleared := by
    rw [iterationExit repeated live rfl]
    simp [cleared, repeated, started, afterSetup, BitVec.add_assoc]
  have movResult : step setResult cleared = moved := by
    rw [result_eq cleared live]
    simp [moved, cleared, BitVec.add_assoc]
  have retResult : step ret moved = afterCall s := by
    rw [return_eq moved live (returnAfter.symm ▸ canonicalLink), returnAfter]
    rfl
  have ending : Retires s.rip stop repeated
      [⟨s.rip + 5, 2, none, none⟩, ⟨s.rip + 7, 3, none, none⟩,
       ⟨s.rip + 10, 1, some (s.regs.rsp, 8), none⟩] (afterCall s) := by
    have one := oneStep (stop := stop) repeated zeroBytes live (fun e => h5 e.symm) fRep
    have two := oneStep (stop := stop) cleared setResult live (fun e => h7 e.symm) fMov
    have three := oneStep (stop := stop) moved ret live (fun e => h10 e.symm) fRet
    rw [repExit] at one
    rw [movResult] at two
    rw [retResult] at three
    exact one.append (two.append three)
  exact head.append (writes.append ending)

end Discv5.Zero.X86_64
