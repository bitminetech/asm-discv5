import Proofs.Discv5ItemUIntX86_64

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

namespace Discv5.ItemUInt.X86_64

open X86 Discv5.Baseline

private theorem fetch_at {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (i : Fin 23) (ip : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    fetch base s = some instructions[i.val]! := by
  have within : offsets[i.val]! < 2^64 :=
    (show ∀ j : Fin 23, offsets[j.val]! < 2^64 from by decide +kernel) i
  have diff : s.rip - base = BitVec.ofNat 64 offsets[i.val]! := by
    rw [ip, BitVec.add_comm, BitVec.add_sub_cancel]
  unfold fetch
  rw [loaded, diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt within]
  have commutes := congrArg (fun xs : List (Option Instr) => xs[i.val]!) decoded_image
  simpa [getElem!_pos, show i.val < offsets.length from i.isLt,
    show i.val < instructions.length from i.isLt] using commutes

theorem Retires.trans {base : Address} {a b c : Cpu} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next i live fetched member step frame tail ih =>
    exact .next i live fetched member step frame (ih second)

theorem Retires.frame {base : Address} {a b : Cpu} {xs : List Access}
    (run : Retires base a xs b) : protectedState a = protectedState b := by
  induction run with
  | done => rfl
  | next _ _ _ _ _ frame _ ih => exact frame.trans ih


theorem Retires.memory {base : Address} {s t : Cpu} {trace : List Access}
    (run : Retires base s trace t) : t.mem = s.mem := (congrArg Cpu.mem run.frame).symm

private theorem retire {base : Address} {s : Cpu} {event : Access} {regs : Regs} {ip : Address}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 23)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (obs : observe instructions[i.val]! s = event)
    (effect : Effect s (step instructions[i.val]! s) regs ip) :
    Retires base s [event] (step instructions[i.val]! s) := by
  have member : instructions[i.val]! ∈ instructions := by
    rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
    exact List.getElem_mem i.isLt
  rw [← obs]
  exact .next _ live (fetch_at loaded i pc) member rfl effect.frame (.done _)

private theorem retire_plain {base : Address} {s : Cpu} {regs : Regs} {ip : Address}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (i : Fin 23)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (plainInsn : observe instructions[i.val]! s = ⟨s.rip,instructions[i.val]!.len,none⟩)
    (effect : Effect s (step instructions[i.val]! s) regs ip) :
    Retires base s [plain base offsets[i.val]! instructions[i.val]!.len] (step instructions[i.val]! s) :=
  retire loaded live i pc (plainInsn.trans (by rw [pc]; rfl)) effect

private theorem add_offset (b : Address) (p q : Nat) :
    b + BitVec.ofNat 64 p + BitVec.ofNat 64 q = b + BitVec.ofNat 64 (p+q) := by
  rw [BitVec.add_assoc,BitVec.ofNat_add]

abbrev CodeCanonical (s : Cpu) : Prop := ∀ i < 73, canonical (s.rip + BitVec.ofNat 64 i) = true

private theorem branch_at {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (i : Fin 23) (cond : Cc) (disp : Address)
    (insn : instructions[i.val]! = ⟨.jcc cond disp,2⟩)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!)
    (target : Address) (eq : s.rip + 2#64 + disp = target) (can : canonical target = true)
    (take : Bool) (value : cond.eval s.flags = take) :
    Retires base s [plain base offsets[i.val]! 2] (step instructions[i.val]! s) ∧
      Effect s (step instructions[i.val]! s) s.regs (if take then target else s.rip + 2#64) := by
  have semantic := checked_branch s live cond disp (by rw [eq]; exact can)
  rw [eq,value,← insn] at semantic
  refine ⟨retire loaded live i pc ?_ semantic,semantic⟩
  rw [insn]
  change Access.mk s.rip 2 none = _
  rw [pc]
  rfl

private theorem ret_at {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 72#64) (can : canonical (continuation s) = true) :
    ∃ t, Retires base s [returned base s.regs.rsp] t ∧ t.rip = continuation s ∧
      t.regs = {s.regs with rsp := s.regs.rsp + 8#64} := by
  have e := returning s live can
  let t := step instructions[22]! s
  have r : Retires base s [returned base s.regs.rsp] t := by
    refine retire loaded live 22 pc ?_ e
    change Access.mk s.rip 1 (some (s.regs.rsp,8)) = _
    rw [pc]
    rfl
  exact ⟨t,r,e.ipEq,e.regsEq⟩

private theorem done {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 67#64) (target : canonical (continuation s) = true) :
    ∃ t, Retires base s [plain base 67 5,returned base s.regs.rsp] t ∧ t.rip = continuation s ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = s.regs.rax ∧ t.regs.rdx = 1#64 := by
  let u := step instructions[21]! s
  have e := success s live
  have first := retire_plain loaded live 21 pc rfl e
  have whereU : u.rip = base + 72#64 := by rw [show u.rip = _ from e.ipEq,pc]; exact add_offset base 67 5
  have mem : u.mem = s.mem := e.memory
  have reg : u.regs = {s.regs with rdx := 1#64} := e.regsEq
  have link : continuation u = continuation s := by simp [continuation,mem,reg]
  obtain ⟨t,tail,ret,g⟩ := ret_at (mem ▸ loaded) (e.live live) whereU (by rw [link]; exact target)
  rw [reg] at tail
  exact ⟨t,first.trans tail,ret.trans link,by rw [g,reg],by rw [g,reg],by rw [g,reg]⟩

private theorem round {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 48#64) (target : canonical (base + 48#64) = true) :
    ∃ t, Retires base s
      [plain base 48 4,read base 52 4 s.regs.r8 1,plain base 56 3,plain base 59 3,
        plain base 62 3,plain base 65 2] t ∧
      t.rip = (if s.regs.rcx - 1#64 = 0#64 then base + 67#64 else base + 48#64) ∧
      t.regs = {s.regs with r8 := s.regs.r8 + 1#64, rcx := s.regs.rcx - 1#64, rax := Discv5.LoadBE.appendByte s.regs.rax (UInt8.ofBitVec (s.mem.read s.regs.r8)), r9 := (s.mem.read s.regs.r8).zeroExtend 64} := by
  let u := step instructions[15]! s
  have e1 := shift_byte s live
  have r1 := retire_plain loaded live 15 pc rfl e1
  have p1 : u.rip = base + 52#64 := by rw [show u.rip = _ from e1.ipEq,pc]; exact add_offset base 48 4
  have g1 : u.regs = {s.regs with rax := s.regs.rax <<< 8} := e1.regsEq
  have m1 := e1.memory
  have l1 := e1.live live
  let v := step instructions[16]! u
  have e2 := read_byte u l1
  have r2 : Retires base u [read base 52 4 s.regs.r8 1] v := by
    refine retire (m1 ▸ loaded) l1 16 p1 ?_ e2
    change Access.mk u.rip 4 (some (({base := some .r8} : Ea).addr u (u.rip + 4),1)) = _
    simp [p1,g1,Ea.addr,Ea.offset,Regs.get,read]
  have p2 : v.rip = base + 56#64 := by rw [show v.rip = _ from e2.ipEq,p1]; exact add_offset base 52 4
  have g2 : v.regs = {s.regs with rax := s.regs.rax <<< 8,r9 := (s.mem.read s.regs.r8).zeroExtend 64} := by
    have gu := e2.regsEq
    rw [m1,g1] at gu
    exact gu
  have m2 := e2.memory.trans m1
  have l2 := e2.live l1
  let w := step instructions[17]! v
  have e3 := combine v l2
  have r3 := retire_plain (m2 ▸ loaded) l2 17 p2 rfl e3
  have p3 : w.rip = base + 59#64 := by rw [show w.rip = _ from e3.ipEq,p2]; exact add_offset base 56 3
  have g3 : w.regs = {s.regs with rax := Discv5.LoadBE.appendByte s.regs.rax (UInt8.ofBitVec (s.mem.read s.regs.r8)), r9 := (s.mem.read s.regs.r8).zeroExtend 64} := by rw [show w.regs = _ from e3.regsEq,g2]; rfl
  have m3 := e3.memory.trans m2
  have l3 := e3.live l2
  let x := step instructions[18]! w
  have e4 := inc_ptr w l3
  have r4 := retire_plain (m3 ▸ loaded) l3 18 p3 rfl e4
  have p4 : x.rip = base + 62#64 := by rw [show x.rip = _ from e4.ipEq,p3]; exact add_offset base 59 3
  have m4 := e4.memory.trans m3
  have l4 := e4.live l3
  let y := step instructions[19]! x
  obtain ⟨e5,flag⟩ := dec_count x l4
  have r5 := retire_plain (m4 ▸ loaded) l4 19 p4 rfl e5
  have p5 : y.rip = base + 65#64 := by rw [show y.rip = _ from e5.ipEq,p4]; exact add_offset base 62 3
  have count : x.regs.rcx = s.regs.rcx := by rw [show x.regs = _ from e4.regsEq,g3]
  have direction : Cc.eval .ne y.flags = !(s.regs.rcx - 1#64 == 0#64) := by
    change y.flags.zf = _ at flag
    change (!y.flags.zf) = _
    rw [flag,count]
  have eq : y.rip + 2#64 + (-19#64) = base + 48#64 := by rw [p5,BitVec.add_assoc,BitVec.add_assoc]; rfl
  let t := step instructions[20]! y
  obtain ⟨r6,e6⟩ := branch_at ((e5.memory.trans m4) ▸ loaded) (e5.live l4) 20 .ne (-19#64)
    rfl p5 _ eq target _ direction
  refine ⟨t,r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6)))),?_,?_⟩
  · rw [show t.rip = _ from e6.ipEq,p5]
    by_cases z : s.regs.rcx - 1#64 = 0#64 <;> simp [z,BitVec.add_assoc]
  · rw [show t.regs = y.regs from e6.regsEq,show y.regs = _ from e5.regsEq,
      show x.regs = _ from e4.regsEq,g3]

private theorem loop {base : Address} {s : Cpu} (n : Nat) (bound : n ≤ 8)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (pc : s.rip = (if n = 0 then base + 67#64 else base + 48#64))
    (count : s.regs.rcx = BitVec.ofNat 64 n) (back : canonical (base + 48#64) = true)
    (target : canonical (continuation s) = true) :
    ∃ t, Retires base s (loopTrace base s.regs.rsp n s.regs.r8) t ∧ t.rip = continuation s ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rdx = 1#64 ∧
      t.regs.rax = Discv5.LoadBE.accumulate s.regs.rax
        ((Discv5.Copy.X86_64.readBytes s.mem s.regs.r8 n).map UInt8.ofBitVec) := by
  induction n generalizing s with
  | zero =>
    obtain ⟨t,run,ret,sp,num,ok⟩ := done loaded live pc target
    exact ⟨t,run,ret,sp,ok,num⟩
  | succ n ih =>
    obtain ⟨u,run,ip,g⟩ := round loaded live (by simpa using pc) back
    have mem := run.memory
    have liveU : u.ms = none := (congrArg Cpu.ms run.frame).symm.trans live
    have remain : s.regs.rcx - 1#64 = BitVec.ofNat 64 n := by
      rw [count,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have zero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
      constructor
      · intro h
        have hn := congrArg BitVec.toNat h
        change n % 2^64 = 0 at hn
        rwa [Nat.mod_eq_of_lt (by omega)] at hn
      · rintro rfl
        rfl
    have nextPC : u.rip = (if n = 0 then base + 67#64 else base + 48#64) := by rw [ip,remain]; simp [zero]
    have cont : continuation u = continuation s := by simp [continuation,mem,g]
    obtain ⟨t,tail,ret,sp,ok,val⟩ := ih (s := u) (by omega) (mem ▸ loaded) liveU nextPC
      (by rw [g,remain]) (by rw [cont]; exact target)
    have ptr : u.regs.r8 = s.regs.r8 + 1#64 := congrArg Regs.r8 g
    have stk : u.regs.rsp = s.regs.rsp := by rw [g]
    rw [stk,ptr] at tail
    refine ⟨t,run.trans tail,ret.trans cont,by rw [sp,stk],ok,?_⟩
    rw [val,g,mem]
    rfl

private theorem entry_path {s : Cpu} (loaded : ImageLoaded s.rip s.mem) (live : s.ms = none)
    (code : CodeCanonical s) :
    ∃ t, Retires s.rip s [plain s.rip 0 2,plain s.rip 2 2,plain s.rip 4 3,plain s.rip 7 2] t ∧
      t.rip = (if item s = 0#64 then s.rip + 72#64 else s.rip + 9#64) ∧
      t.regs = {s.regs with rax := 0,rdx := 0} := by
  let b := s.rip
  let u := step instructions[0]! s
  have e0 := zero_status s live
  have p0 : u.rip = b + 2#64 := e0.ipEq
  have r0 := retire_plain loaded live 0 (BitVec.add_zero _).symm rfl e0
  let v := step instructions[1]! u
  have l1 := e0.live live
  have e1 := zero_value u l1
  have p1 : v.rip = b + 4#64 := by rw [show v.rip = _ from e1.ipEq,p0]; exact add_offset b 2 2
  have m1 := e1.memory.trans e0.memory
  have r1 := retire_plain (e0.memory ▸ loaded) l1 1 p0 rfl e1
  have g1 : v.regs = {s.regs with rax := 0,rdx := 0} := by
    rw [show v.regs = _ from e1.regsEq,show u.regs = _ from e0.regsEq]
  let w := step instructions[2]! v
  obtain ⟨e2,zf⟩ := test_item v (e1.live l1)
  have p2 : w.rip = b + 7#64 := by rw [show w.rip = _ from e2.ipEq,p1]; exact add_offset b 4 3
  have r2 := retire_plain (m1 ▸ loaded) (e1.live l1) 2 p1 rfl e2
  have eq : w.rip + 2#64 + 63#64 = b + 72#64 := by rw [p2,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have test : Cc.eval .e w.flags = (item s == 0#64) := by
    change w.flags.zf = _
    rw [show w.flags.zf = _ from zf]
    change (v.regs.rsi == 0#64) = _
    rw [g1]
  let t := step instructions[3]! w
  obtain ⟨r3,e3⟩ := branch_at ((e2.memory.trans m1) ▸ loaded) (e2.live (e1.live l1)) 3 .e 63
    rfl p2 _ eq (code 72 (by decide)) _ test
  refine ⟨t,r0.trans (r1.trans (r2.trans r3)),?_,e3.regsEq.trans (e2.regsEq.trans g1)⟩
  rw [show t.rip = _ from e3.ipEq,p2]
  by_cases h : item s = 0#64 <;> simp [h,BitVec.add_assoc,b]

private theorem kind_path {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 9#64) (can : canonical (base + 72#64) = true) :
    ∃ t, Retires base s [read base 9 4 (item s) 8,plain base 13 2] t ∧
      t.rip = (if kind s = 1#64 then base + 15#64 else base + 72#64) ∧ t.regs = s.regs := by
  let u := step instructions[4]! s
  obtain ⟨e1,zf⟩ := compare_kind s live
  have p1 : u.rip = base + 13#64 := by rw [show u.rip = _ from e1.ipEq,pc]; exact add_offset base 9 4
  have first : Retires base s [read base 9 4 (item s) 8] u := by
    refine retire loaded live 4 pc ?_ e1
    change Access.mk s.rip 4 (some (({base := some .rsi} : Ea).addr s (s.rip+4#64),8)) = _
    simp [Ea.addr,Ea.offset,Regs.get,pc,read,item]
  have eq : u.rip + 2#64 + 57#64 = base + 72#64 := by rw [p1,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have test : Cc.eval .ne u.flags = !(kind s == 1#64) := by
    change (!u.flags.zf) = _
    rw [show u.flags.zf = _ from zf]
  let t := step instructions[5]! u
  obtain ⟨rest,e2⟩ := branch_at (e1.memory ▸ loaded) (e1.live live) 5 .ne 57 rfl p1 _ eq can _ test
  refine ⟨t,first.trans rest,?_,e2.regsEq.trans e1.regsEq⟩
  rw [show t.rip = _ from e2.ipEq,p1]
  by_cases h : kind s = 1#64 <;> simp [h,BitVec.add_assoc]

private theorem length_path {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 15#64) (can : canonical (base + 72#64) = true) :
    ∃ t, Retires base s [read base 15 4 (item s + 16#64) 8,plain base 19 4,plain base 23 2] t ∧
      t.rip = (if 8 < (length s).toNat then base + 72#64 else base + 25#64) ∧
      t.regs = {s.regs with rcx := length s} := by
  let u := step instructions[6]! s
  have e1 := load_count s live
  have p1 : u.rip = base + 19#64 := by rw [show u.rip = _ from e1.ipEq,pc]; exact add_offset base 15 4
  have r1 : Retires base s [read base 15 4 (item s + 16#64) 8] u := by
    refine retire loaded live 6 pc ?_ e1
    change Access.mk s.rip 4 (some (({base := some .rsi,disp := 16} : Ea).addr s (s.rip+4#64),8)) = _
    simp [Ea.addr,Ea.offset,Regs.get,pc,read,item]
  let v := step instructions[7]! u
  obtain ⟨e2,cond⟩ := compare_size u (e1.live live)
  have p2 : v.rip = base + 23#64 := by rw [show v.rip = _ from e2.ipEq,p1]; exact add_offset base 19 4
  have r2 := retire_plain (e1.memory ▸ loaded) (e1.live live) 7 p1 rfl e2
  have eq : v.rip + 2#64 + 47#64 = base + 72#64 := by rw [p2,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have test : Cc.eval .a v.flags = decide (8 < (length s).toNat) := by
    rw [show Cc.eval .a v.flags = _ from cond]
    rw [show u.regs = _ from e1.regsEq]
  let t := step instructions[8]! v
  obtain ⟨r3,e3⟩ := branch_at ((e2.memory.trans e1.memory) ▸ loaded) (e2.live (e1.live live))
    8 .a 47 rfl p2 _ eq can _ test
  refine ⟨t,r1.trans (r2.trans r3),?_,e3.regsEq.trans (e2.regsEq.trans e1.regsEq)⟩
  rw [show t.rip = _ from e3.ipEq,p2]
  by_cases h : 8 < (length s).toNat <;> simp [h,BitVec.add_assoc]

private theorem prepare_payload {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 25#64) (can : canonical (base + 67#64) = true) :
    ∃ t, Retires base s [read base 25 4 (item s + 8#64) 8,plain base 29 8,plain base 37 3,plain base 40 2] t ∧
      t.rip = (if s.regs.rcx = 0#64 then base + 67#64 else base + 42#64) ∧
      t.regs = {s.regs with r8 := payloadAddress s} := by
  let u := step instructions[9]! s
  have e1 := load_offset s live
  have p1 : u.rip = base + 29#64 := by rw [show u.rip = _ from e1.ipEq,pc]; exact add_offset base 25 4
  have r1 : Retires base s [read base 25 4 (item s + 8#64) 8] u := by
    refine retire loaded live 9 pc ?_ e1
    change Access.mk s.rip 4 (some (({base := some .rsi,disp := 8} : Ea).addr s (s.rip+4#64),8)) = _
    simp [Ea.addr,Ea.offset,Regs.get,pc,read,item]
  let v := step instructions[10]! u
  have e2 := point_payload u (e1.live live)
  have g2 : v.regs = {s.regs with r8 := payloadAddress s} := by
    have g : v.regs = _ := e2.regsEq
    change v.regs = {u.regs with r8 := u.regs.rdi + 9408#64 + u.regs.r8} at g
    rw [show u.regs = _ from e1.regsEq] at g
    exact g
  have p2 : v.rip = base + 37#64 := by rw [show v.rip = _ from e2.ipEq,p1]; exact add_offset base 29 8
  have m2 := e2.memory.trans e1.memory
  have r2 := retire_plain (e1.memory ▸ loaded) (e1.live live) 10 p1 rfl e2
  let w := step instructions[11]! v
  obtain ⟨e3,zf⟩ := test_count v (e2.live (e1.live live))
  have r3 := retire_plain (m2 ▸ loaded) (e2.live (e1.live live)) 11 p2 rfl e3
  have p3 : w.rip = base + 40#64 := by rw [show w.rip = _ from e3.ipEq,p2]; exact add_offset base 37 3
  have eq : w.rip + 2#64 + 25#64 = base + 67#64 := by rw [p3,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have test : Cc.eval .e w.flags = (s.regs.rcx == 0#64) := by
    change w.flags.zf = _
    rw [show w.flags.zf = _ from zf,g2]
  let t := step instructions[12]! w
  obtain ⟨r4,e4⟩ := branch_at ((e3.memory.trans m2) ▸ loaded) (e3.live (e2.live (e1.live live)))
    12 .e 25 rfl p3 _ eq can _ test
  refine ⟨t,r1.trans (r2.trans (r3.trans r4)),?_,e4.regsEq.trans (e3.regsEq.trans g2)⟩
  rw [show t.rip = _ from e4.ipEq,p3]
  by_cases h : s.regs.rcx = 0#64 <;> simp [h,BitVec.add_assoc]

private theorem leading_byte {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (live : s.ms = none) (pc : s.rip = base + 42#64) (can : canonical (base + 72#64) = true) :
    ∃ t, Retires base s [read base 42 4 s.regs.r8 1,plain base 46 2] t ∧
      t.rip = (if s.mem.read s.regs.r8 = 0#8 then base + 72#64 else base + 48#64) ∧ t.regs = s.regs := by
  let u := step instructions[13]! s
  obtain ⟨e1,zf⟩ := compare_first s live
  have p1 : u.rip = base + 46#64 := by rw [show u.rip = _ from e1.ipEq,pc]; exact add_offset base 42 4
  have first : Retires base s [read base 42 4 s.regs.r8 1] u := by
    refine retire loaded live 13 pc ?_ e1
    change Access.mk s.rip 4 (some (({base := some .r8} : Ea).addr s (s.rip+4#64),1)) = _
    simp [Ea.addr,Ea.offset,Regs.get,pc,read]
  have eq : u.rip + 2#64 + 24#64 = base + 72#64 := by rw [p1,BitVec.add_assoc,BitVec.add_assoc]; rfl
  let t := step instructions[14]! u
  obtain ⟨rest,e2⟩ := branch_at (e1.memory ▸ loaded) (e1.live live) 14 .e 24 rfl p1 _ eq can _ zf
  refine ⟨t,first.trans rest,?_,e2.regsEq.trans e1.regsEq⟩
  rw [show t.rip = _ from e2.ipEq,p1]
  by_cases h : s.mem.read s.regs.r8 = 0#8 <;> simp [h,BitVec.add_assoc]

private theorem preserved_inputs {b : Address} {s t : Cpu} {trace : List Access} (run : Retires b s trace t) :
    t.mem = s.mem ∧ item t = item s ∧ scratch t = scratch s := by
  exact ⟨run.memory, (congrArg (fun q : Cpu => q.regs.rsi) run.frame).symm,
    (congrArg (fun q : Cpu => q.regs.rdi) run.frame).symm⟩

private theorem fail_tail {s u : Cpu} {trace : List Access} (loaded : ImageLoaded s.rip s.mem)
    (live : s.ms = none) (target : canonical (continuation s) = true)
    (pre : Retires s.rip s trace u) (pc : u.rip = s.rip + 72#64)
    (stack : u.regs.rsp = s.regs.rsp) (value : u.regs.rax = 0#64) (status : u.regs.rdx = 0#64) :
    ∃ t, Retires s.rip s (trace ++ [returned s.rip s.regs.rsp]) t ∧ t.rip = continuation s ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = 0#64 ∧ t.regs.rdx = 0#64 := by
  have loadedU : ImageLoaded s.rip u.mem := pre.memory ▸ loaded
  have liveU : u.ms = none := (congrArg Cpu.ms pre.frame).symm.trans live
  have same : continuation u = continuation s := by simp [continuation,pre.memory,stack]
  obtain ⟨t,rest,ret,g⟩ := ret_at loadedU liveU pc (by rw [same]; exact target)
  rw [stack] at rest
  exact ⟨t,pre.trans rest,ret.trans same,by rw [g,stack],by rw [g,value],by rw [g,status]⟩

private theorem body {s u : Cpu} {trace : List Access} (loaded : ImageLoaded s.rip s.mem)
    (live : s.ms = none) (code : CodeCanonical s) (target : canonical (continuation s) = true)
    (pre : Retires s.rip s trace u) (pc : u.rip = s.rip + 25#64)
    (stack : u.regs.rsp = s.regs.rsp) (value : u.regs.rax = 0#64) (status : u.regs.rdx = 0#64)
    (count : u.regs.rcx = length s) (valid : parsedBytes s) :
    ∃ t, Retires s.rip s (trace ++ [read s.rip 25 4 (item s + 8#64) 8,plain s.rip 29 8,
        plain s.rip 37 3,plain s.rip 40 2] ++
      (if length s = 0#64 then [plain s.rip 67 5,returned s.rip s.regs.rsp]
      else [read s.rip 42 4 (payloadAddress s) 1,plain s.rip 46 2] ++
        if s.mem.read (payloadAddress s) = 0#8 then [returned s.rip s.regs.rsp]
        else loopTrace s.rip s.regs.rsp (length s).toNat (payloadAddress s))) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = (result s).getD 0 ∧ t.regs.rdx = (if (result s).isSome then 1#64 else 0#64) := by
  obtain ⟨mem,item,scratch⟩ := preserved_inputs pre
  have liveU : u.ms = none := (congrArg Cpu.ms pre.frame).symm.trans live
  obtain ⟨v,setup,atPC,regs⟩ := prepare_payload (mem ▸ loaded) liveU pc (code 67 (by decide))
  rw [item] at setup
  rw [count] at atPC
  have pV : v.regs.r8 = payloadAddress s := by
    rw [regs]
    change payloadAddress u = payloadAddress s
    simp only [payloadAddress,payloadOffset,item,scratch,mem]
  have spV : v.regs.rsp = s.regs.rsp := by rw [regs]; exact stack
  have nV : v.regs.rcx = length s := by rw [regs]; exact count
  have aV : v.regs.rax = 0#64 := by rw [regs]; exact value
  have okV : v.regs.rdx = 0#64 := by rw [regs]; exact status
  have initial := pre.trans setup
  have liveV : v.ms = none := (congrArg Cpu.ms initial.frame).symm.trans live
  have memV := initial.memory
  have afterV : continuation v = continuation s := by simp [continuation,memV,spV]
  have loadV : ImageLoaded s.rip v.mem := memV ▸ loaded
  rcases valid with ⟨present,bytes,bound⟩
  have fits : ¬8 < (length s).toNat := by omega
  by_cases empty : length s = 0#64
  · obtain ⟨t,tail,ret,sp,out,ok⟩ := done loadV liveV (by simpa [empty] using atPC)
      (by rw [afterV]; exact target)
    rw [spV] at tail
    refine ⟨t,by simpa [empty,List.append_assoc] using initial.trans tail,
      ret.trans afterV,by rw [sp,spV],?_,?_⟩
    · rw [out,aV]
      simp [result,reference,present,bytes,fits,empty]
    · rw [ok]
      simp [result,reference,present,bytes,fits,empty]
  · have positive : (length s).toNat ≠ 0 := fun eq => empty (BitVec.eq_of_toNat_eq eq)
    have bytesHead : (payload s).head? = some (s.mem.read (payloadAddress s)) := by
      have step : (length s).toNat = ((length s).toNat-1)+1 := by omega
      have shape := congrArg (Discv5.Copy.X86_64.readBytes s.mem (payloadAddress s)) step
      change (payload s).head? = _
      rw [show payload s = _ from shape]
      rfl
    obtain ⟨w,lead,atW,g⟩ := leading_byte loadV liveV (by simpa [empty] using atPC) (code 72 (by decide))
    rw [pV,memV] at atW
    rw [pV] at lead
    have headRun := initial.trans lead
    have pW : w.regs.r8 = payloadAddress s := by rw [g]; exact pV
    have spW : w.regs.rsp = s.regs.rsp := by rw [g]; exact spV
    have nW : w.regs.rcx = length s := by rw [g]; exact nV
    have aW : w.regs.rax = 0#64 := by rw [g]; exact aV
    have okW : w.regs.rdx = 0#64 := by rw [g]; exact okV
    by_cases z : s.mem.read (payloadAddress s) = 0#8
    · obtain ⟨t,run,ret,sp,out,ok⟩ := fail_tail loaded live target headRun (by simpa [z] using atW) spW aW okW
      refine ⟨t,by simpa [empty,z,List.append_assoc] using run,ret,sp,?_,?_⟩
      · rw [out]
        simp [result,reference,present,bytes,fits,empty,bytesHead,z]
      · rw [ok]
        simp [result,reference,present,bytes,fits,empty,bytesHead,z]
    · have liveW : w.ms = none := (congrArg Cpu.ms headRun.frame).symm.trans live
      have mW := headRun.memory
      have linkW : continuation w = continuation s := by simp [continuation,mW,spW]
      obtain ⟨t,rest,ret,sp,ok,val⟩ := loop (s := w) (length s).toNat bound (mW ▸ loaded) liveW
        (by simpa [positive,z] using atW) (by rw [nW]; simp [BitVec.ofNat_toNat]) (code 48 (by decide))
        (by rw [linkW]; exact target)
      rw [pW,spW] at rest
      refine ⟨t,by simpa [empty,z,List.append_assoc] using headRun.trans rest,ret.trans linkW,by rw [sp,spW],?_,?_⟩
      · rw [val,aW,mW,pW]
        have size : (payload s |>.map UInt8.ofBitVec).length ≤ 8 := by
          have size (n : Nat) (p : Address) : (Discv5.Copy.X86_64.readBytes s.mem p n).length = n := by
            induction n generalizing p with
            | zero => rfl
            | succ n ih => simp [Discv5.Copy.X86_64.readBytes,ih]
          rw [List.length_map,size]
          exact bound
        have h := Discv5.LoadBE.accumulate_matches_reference _ size
        have acc : Discv5.LoadBE.accumulate 0 (payload s |>.map UInt8.ofBitVec) =
            BitVec.ofNat 64 (Discv5.LoadBE.reference (payload s |>.map UInt8.ofBitVec)) := by
          rw [← h]
          simp [BitVec.ofNat_toNat]
        change Discv5.LoadBE.accumulate 0 (payload s |>.map UInt8.ofBitVec) = _
        rw [acc]
        simp [result,reference,present,bytes,fits,empty,bytesHead,z]
      · rw [ok]
        simp [result,reference,present,bytes,fits,empty,bytesHead,z]

theorem replay {s : Cpu} (loaded : ImageLoaded s.rip s.mem) (live : s.ms = none)
    (code : CodeCanonical s) (target : canonical (continuation s) = true) :
    ∃ t, Retires s.rip s (callTrace s) t ∧ t.rip = continuation s ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.regs.rax = (result s).getD 0 ∧
      t.regs.rdx = (if (result s).isSome then 1#64 else 0#64) := by
  obtain ⟨u,first,pc,g⟩ := entry_path loaded live code
  have sp : u.regs.rsp = s.regs.rsp := by rw [g]
  have a : u.regs.rax = 0#64 := by rw [g]; rfl
  have ok : u.regs.rdx = 0#64 := by rw [g]; rfl
  by_cases missing : item s = 0#64
  · obtain ⟨t,run,ret,stack,value,status⟩ :=
      fail_tail loaded live target first (by simpa [missing] using pc) sp a ok
    exact ⟨t,by simpa [callTrace,missing] using run,ret,stack,
      by simp [value,result,reference,missing],by simp [status,result,reference,missing]⟩
  · obtain ⟨m,it,_⟩ := preserved_inputs first
    have liveU : u.ms = none := (congrArg Cpu.ms first.frame).symm.trans live
    obtain ⟨v,kindRun,pV,regV⟩ := kind_path (m ▸ loaded) liveU (by simpa [missing] using pc) (code 72 (by decide))
    rw [it] at kindRun
    have sameKind : kind u = kind s := by change u.mem.readN (item u) 8 = _; rw [m,it]
    rw [sameKind] at pV
    have second := first.trans kindRun
    have spV : v.regs.rsp = s.regs.rsp := by rw [regV]; exact sp
    have aV : v.regs.rax = 0#64 := by rw [regV]; exact a
    have okV : v.regs.rdx = 0#64 := by rw [regV]; exact ok
    by_cases bytes : kind s = 1#64
    · obtain ⟨mV,itV,_⟩ := preserved_inputs second
      have liveV : v.ms = none := (congrArg Cpu.ms second.frame).symm.trans live
      obtain ⟨w,sizeRun,pW,regW⟩ := length_path (mV ▸ loaded) liveV (by simpa [bytes] using pV) (code 72 (by decide))
      rw [itV] at sizeRun
      have sameSize : length v = length s := by change v.mem.readN (item v + 16#64) 8 = _; rw [mV,itV]
      rw [sameSize] at pW
      have third := second.trans sizeRun
      have spW : w.regs.rsp = s.regs.rsp := by rw [regW]; exact spV
      have aW : w.regs.rax = 0#64 := by rw [regW]; exact aV
      have okW : w.regs.rdx = 0#64 := by rw [regW]; exact okV
      have sizeW : w.regs.rcx = length s := by rw [regW]; exact sameSize
      by_cases tooLong : 8 < (length s).toNat
      · obtain ⟨t,run,ret,stack,value,status⟩ :=
          fail_tail loaded live target third (by simpa [tooLong] using pW) spW aW okW
        exact ⟨t,by simpa [callTrace,missing,bytes,tooLong,List.append_assoc] using run,ret,stack,
          by simp [value,result,reference,missing,tooLong],by simp [status,result,reference,missing,tooLong]⟩
      · obtain ⟨t,run,ret,stack,value,status⟩ := body loaded live code target third
          (by simpa [tooLong] using pW) spW aW okW sizeW ⟨missing,bytes,by omega⟩
        exact ⟨t,by simpa [callTrace,missing,bytes,tooLong,List.append_assoc] using run,ret,stack,value,status⟩
    · obtain ⟨t,run,ret,stack,value,status⟩ :=
        fail_tail loaded live target second (by simpa [bytes] using pV) spV aV okV
      exact ⟨t,by simpa [callTrace,missing,bytes,List.append_assoc] using run,ret,stack,
        by simp [value,result,reference,missing,bytes],by simp [status,result,reference,missing,bytes]⟩

end Discv5.ItemUInt.X86_64
