import Models.Discv5ItemUIntARM64
import Proofs.Discv5LoadBE
import Proofs.Discv5CopyARM64Memory
import Proofs.Discv5RLPHeaderARM64

set_option linter.unusedSimpArgs false

namespace Discv5.ItemUInt.ARM64

open Arm64 Discv5.Baseline
open Discv5.RLPHeader.ARM64 (add64 sub64)

theorem decoded_image : words.map decode = instructions.map some := by decide +kernel

theorem fetch_at {base : Address} {memory : Memory} (loaded : ImageLoaded base memory)
    (i : Fin 23) : (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some instructions[i.val]! := by
  obtain ⟨alignment, executable, word⟩ := loaded i
  have unhooked (address : Address) : (program base).externAt? address = none := rfl
  simp only [Program.fetchMem, unhooked, Option.isSome_none, Bool.false_eq_true, ite_false,
    alignment, ne_eq, not_true_eq_false, executable, Bool.not_true, word]
  have atI := congrArg (fun codes : List (Option Instr) => codes[i.val]!) decoded_image
  simpa [getElem!_pos, show i.val < words.length from i.isLt,
    show i.val < instructions.length from i.isLt] using atI

theorem Preserves.refl (s : State) : Preserves s s := ⟨rfl, fun _ _ _ _ _ => rfl⟩

theorem Preserves.trans {s t u : State} (a : Preserves s t) (b : Preserves t u) : Preserves s u :=
  ⟨b.ambient.trans a.ambient, fun i h1 h2 h3 h4 =>
    (b.registers i h1 h2 h3 h4).trans (a.registers i h1 h2 h3 h4)⟩

theorem Preserves.link {s t : State} (h : Preserves s t) : link t = link s :=
  h.registers 30#5 (by decide) (by decide) (by decide) (by decide)

theorem Retires.trans {base : Address} {a b c : State} {xs ys : List Access}
    (first : Retires base a xs b) (second : Retires base b ys c) : Retires base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next i live fetched member step preserves rest ih => exact .next i live fetched member step preserves (ih second)

theorem Retires.preserves {base : Address} {s t : State} {trace : List Access}
    (run : Retires base s trace t) : Preserves s t := by
  induction run with
  | done => exact .refl _
  | next _ _ _ _ _ frame _ ih => exact frame.trans ih

private theorem at_site {base : Address} {s t : State} {event : Access}
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running) (i : Fin 23)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (obs : observe instructions[i.val]! s = event) (frame : Preserves s t)
    (step : (program base).evalInst instructions[i.val]! s = t) :
    Retires base s [event] t := by
  have fetched := fetch_at loaded i
  rw [← pc] at fetched
  have member : instructions[i.val]! ∈ instructions := by
    rw [getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
    exact List.getElem_mem i.isLt
  rw [← obs]
  exact .next _ live fetched member step frame (.done _)

private def set (s : State) (r : BitVec 5) (v pc : Address) : State :=
  (s.writeReg64 (.gpr r) v).setPC pc

private theorem set_frame {s : State} {r : BitVec 5} {v pc : Address}
    (allowed : r.toNat ≤ 2 ∨ (9 ≤ r.toNat ∧ r.toNat ≤ 13)) : Preserves s (set s r v pc) := by
  refine ⟨rfl, ?_⟩
  intro i h0 h1 h2 h
  have ne : i ≠ r := by intro eq; subst i; omega
  have general : r ≠ 31#5 := fun eq => by subst r; exact (by decide : ¬((31#5).toNat ≤ 2 ∨
    (9 ≤ (31#5).toNat ∧ (31#5).toNat ≤ 13))) allowed
  simp [set, State.setPC, State.writeReg64, RegFile.read, RegFile.write, ne, general]

private theorem stationary {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (i : Fin 23) (pc : s.pc = base + BitVec.ofNat 64 (4*i.val))
    (next : Address) (flags : PState) (obs : observe instructions[i.val]! s = ⟨s.pc, none⟩)
    (execute : (program base).evalInst instructions[i.val]! s = (s.setPState flags).setPC next) :
    Retires base s [plain base (4*i.val)] ((s.setPState flags).setPC next) :=
  at_site loaded live i pc (by rw [obs,pc]; rfl) ⟨rfl,fun _ _ _ _ _ => rfl⟩ execute

private theorem linear {base : Address} {s : State} (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (i : Fin 23) (pc : s.pc = base + BitVec.ofNat 64 (4*i.val)) (r : BitVec 5) (v next : Address)
    (allowed : r.toNat ≤ 2 ∨ (9 ≤ r.toNat ∧ r.toNat ≤ 13))
    (obs : observe instructions[i.val]! s = ⟨s.pc,none⟩)
    (execute : (program base).evalInst instructions[i.val]! s = set s r v next) :
    Retires base s [plain base (4*i.val)] (set s r v next) :=
  at_site loaded live i pc (by rw [obs,pc]; rfl) (set_frame allowed) execute

@[local simp] private theorem set_state_self (s : State) : s.setPState s.pstate = s := by cases s; rfl

private theorem add_offset (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a+b) := by
  rw [BitVec.add_assoc,BitVec.ofNat_add]

private theorem set_pc_effect (s : State) (r : BitVec 5) (v next : Address) (pc : s.pc + 4#64 = next) :
    (s.writeReg64 (.gpr r) v).advancePC = set s r v next := by
  change (s.writeReg64 (.gpr r) v).setPC (s.pc + 4#64) = _
  rw [pc]
  rfl

private theorem ret_at {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 88#64) :
    Retires base s [plain base 88] (s.setPC (link s)) :=
  stationary loaded live 22 pc (link s) s.pstate rfl rfl

private theorem done {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 84#64) :
    ∃ t, Retires base s [plain base 84, plain base 88] t ∧
      t.pc = link s ∧ t.readReg64 .x1 = 1#64 ∧ t.readReg64 .x0 = s.readReg64 .x0 := by
  let u := set s 1 1 (base + 88#64)
  have first : Retires base s [plain base 84] u := by
    apply linear loaded live 21 pc 1 1 _ (by decide) rfl
    exact set_pc_effect _ _ _ _ (by rw [pc]; exact add_offset base 84 4)
  exact ⟨_, first.trans (ret_at (s := u) loaded live rfl), rfl, rfl, rfl⟩

private def cmpFlags (v imm : Address) : PState :=
  (AddWithCarry64 v (~~~imm) true).2

private theorem compare_ne (v imm : Address) :
    ConditionHolds .NE (cmpFlags v imm) = decide (v ≠ imm) := by
  have h := sub64 v imm
  change (AddWithCarry64 v (~~~imm) true).1 = v - imm at h
  change (!((AddWithCarry64 v (~~~imm) true).1 == 0#64)) = _
  rw [h]
  by_cases eq : v = imm
  · simp [eq]
  · have nz : v - imm ≠ 0#64 := fun h => eq (by rwa [BitVec.sub_eq_iff_eq_add,BitVec.zero_add] at h)
    simp [eq,nz]

private theorem compare_hi (v : Address) :
    ConditionHolds .HI (cmpFlags v 8#64) = decide (8 < v.toNat) := by
  let sum := 1#65 + ((~~~(8#64)).setWidth 65 + v.setWidth 65)
  have limit := v.isLt
  have total : sum.toNat = 2^64 - 8 + v.toNat := by
    unfold sum
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 65)]
    change (1 + ((2^64 - 9 + v.toNat) % 2^65)) % 2^65 = _
    rw [Nat.mod_eq_of_lt (by omega : 2^64 - 9 + v.toNat < 2^65),
      Nat.mod_eq_of_lt (by omega : 1 + (2^64 - 9 + v.toNat) < 2^65)]
    omega
  have difference := sub64 v (8#64)
  change sum.truncate 64 = v - 8#64 at difference
  have zero : v - 8#64 = 0#64 ↔ v.toNat = 8 := by
    rw [BitVec.sub_eq_iff_eq_add,BitVec.zero_add]
    exact ⟨fun h => congrArg BitVec.toNat h,fun h => BitVec.eq_of_toNat_eq h⟩
  change (sum.msb && !(sum.truncate 64 == 0#64)) = _
  rw [BitVec.msb_eq_decide,total,difference]
  by_cases gt : 8 < v.toNat
  · have enough : 2^(65-1) ≤ 2^64 - 8 + v.toNat := by omega
    have nonzero : v - 8#64 ≠ 0#64 := fun h => by have := zero.mp h; omega
    simp [enough,nonzero,gt]
  · by_cases eq : v.toNat = 8
    · simp [zero.mpr eq,gt]
    · have less : ¬ 2^(65-1) ≤ 2^64 - 8 + v.toNat := by omega
      simp [less,gt]

private theorem load_word (base : Address) (s : State) (r : BitVec 5) (off : Address)
    (allowed : s.mem.canRead ((s.readReg64 .x2) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr r) (.Offset .x2 off)) s =
      set s r (s.mem.read64 (s.readReg64 .x2 + off)) (s.pc + 4#64) := by
  simp [Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,allowed,State.readReg,State.advancePC,set]
  rfl

private abbrev cursor (s : State) := s.readReg64 (.gpr 12)
private abbrev left (s : State) := s.readReg64 (.gpr 10)

private theorem load_post (base : Address) (s : State) (allowed : s.mem.canRead (cursor s) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr 13) (.PostIndex (.gpr 12) 1)) s =
      set (s.writeReg64 (.gpr 12) (cursor s + 1#64)) 13 ((s.mem.read8 (cursor s)).zeroExtend 64)
        (s.pc + 4#64) := by
  change s.mem.canRead (s.regs.read 12#5) 1 = true at allowed
  simp [Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,allowed,State.readReg64,State.writeReg,
    State.advancePC,set,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  rfl

private theorem loop_round {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (pc : s.pc = base + 68#64)
    (allowed : s.mem.canRead (cursor s) 1 = true) :
    ∃ t, Retires base s [read base 68 (cursor s) 1,plain base 72,plain base 76,plain base 80] t ∧
      t.pc = (if left s = 1#64 then base + 84#64 else base + 68#64) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ cursor t = cursor s + 1#64 ∧ left t = left s - 1#64 ∧
      t.readReg64 .x0 = Discv5.LoadBE.appendByte (s.readReg64 .x0) (UInt8.ofBitVec (s.mem.read8 (cursor s))) := by
  let byte := s.mem.read8 (cursor s)
  let u := set (s.writeReg64 (.gpr 12) (cursor s + 1#64)) 13 (byte.zeroExtend 64) (base + 72#64)
  have r1 : Retires base s [read base 68 (cursor s) 1] u := by
    refine at_site loaded live 17 pc ?_ ?_ ?_
    · change Access.mk s.pc (some (cursor s,1)) = _
      rw [pc]
      rfl
    · exact (show Preserves s (set s 12 (cursor s + 1#64) s.pc) from set_frame (by decide)).trans
        (set_frame (by decide))
    · change (program base).evalInst (.ldr .W32 .B8 false (.gpr 13) (.PostIndex (.gpr 12) 1)) s = _
      rw [load_post _ _ allowed,pc,add_offset base 68 4]
  let value := Discv5.LoadBE.appendByte (s.readReg64 .x0) (UInt8.ofBitVec byte)
  let v := set u 0 value (base + 76#64)
  have r2 : Retires base u [plain base 72] v := by
    apply linear (s := u) loaded live 18 rfl 0 value _ (by decide) rfl
    change (u.writeReg64 .x0 (byte.zeroExtend 64 ||| (s.readReg64 .x0 <<< 8))).advancePC = _
    rw [BitVec.or_comm]
    exact set_pc_effect _ _ _ _ (add_offset base 72 4)
  let flags := cmpFlags (left s) 1#64
  let low := left s - 1#64
  let w := (set v 10 low (base + 80#64)).setPState flags
  have r3 : Retires base v [plain base 76] w := by
    refine at_site (s := v) loaded live 19 rfl rfl ?_ ?_
    · exact (show Preserves v (set v 10 low (base + 80#64)) from set_frame (by decide)).trans
        ⟨rfl,fun _ _ _ _ _ => rfl⟩
    · have arithmetic := sub64 (left s) 1#64
      change (AddWithCarry64 (left s) (~~~(1#64)) true).1 = _ at arithmetic
      change ((v.writeReg64 (.gpr 10) (AddWithCarry64 (left s) (~~~(1#64)) true).1).setPState flags).advancePC = w
      rw [arithmetic]
      change ((v.writeReg64 (.gpr 10) low).setPState flags).setPC (v.pc + 4#64) = w
      rw [show v.pc + 4#64 = base + 80#64 from add_offset base 76 4]
      rfl
  let t := w.setPC (if left s = 1#64 then base + 84#64 else base + 68#64)
  have r4 : Retires base w [plain base 80] t := by
    apply stationary (s := w) loaded live 20 rfl _ w.pstate rfl
    change (if ConditionHolds .NE flags then w.setPC (base + 80#64 + (-12#64)) else w.advancePC) = _
    rw [compare_ne]
    by_cases h : left s = 1#64 <;> simp [t,h,w,set,State.setPState,State.setPC,State.advancePC,BitVec.add_assoc]
  exact ⟨t,r1.trans (r2.trans (r3.trans r4)),rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem loop {base : Address} {s : State} (n : Nat) (bound : n ≤ 8)
    (loaded : ImageLoaded base s.mem) (live : s.status = .Running)
    (pc : s.pc = (if n = 0 then base + 84#64 else base + 68#64))
    (count : left s = BitVec.ofNat 64 n)
    (readable : ∀ i < n, s.mem.canRead (cursor s + BitVec.ofNat 64 i) 1 = true) :
    ∃ t, Retires base s (loopTrace base (cursor s) n) t ∧ t.pc = link s ∧ t.readReg64 .x1 = 1#64 ∧
      t.readReg64 .x0 = Discv5.LoadBE.accumulate (s.readReg64 .x0)
        ((Discv5.Copy.ARM64.readBytes s.mem (cursor s) n).map UInt8.ofBitVec) := by
  induction n generalizing s with
  | zero => simpa [loopTrace,Discv5.Copy.ARM64.readBytes,Discv5.LoadBE.accumulate] using done loaded live pc
  | succ n ih =>
    obtain ⟨u,first,whereU,mem,status,ptr,rem,value⟩ := loop_round loaded live (by simpa using pc)
      (by simpa using readable 0 (by omega))
    have nextCount : left u = BitVec.ofNat 64 n := by
      rw [rem,count,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have nextPC : u.pc = (if n = 0 then base + 84#64 else base + 68#64) := by
      rw [whereU,count]
      have equivalence : BitVec.ofNat 64 (n+1) = 1#64 ↔ n = 0 := by
        constructor
        · intro z
          have h := congrArg BitVec.toNat z
          change (n+1)%2^64 = 1 at h
          rw [Nat.mod_eq_of_lt (by omega)] at h
          omega
        · rintro rfl
          rfl
      simp [equivalence]
    have nextRead (i : Nat) (hi : i < n) : u.mem.canRead (cursor u + BitVec.ofNat 64 i) 1 = true := by
      rw [mem,ptr,add_offset (cursor s) 1 i]
      exact readable (1+i) (by omega)
    obtain ⟨t,tail,ret,ok,out⟩ := ih (s := u) (by omega) (mem ▸ loaded) (status.trans live) nextPC nextCount nextRead
    rw [ptr] at tail
    refine ⟨t,first.trans tail,ret.trans first.preserves.link,ok,?_⟩
    rw [out,value,mem,ptr]
    rfl

private theorem read_meta {base : Address} {s : State} (loaded : ImageLoaded base s.mem)
    (live : s.status = .Running) (i : Fin 23) (r : BitVec 5) (off : Address)
    (pc : s.pc = base + BitVec.ofNat 64 (4*i.val)) (next ptr : Address)
    (normal : s.pc + 4#64 = next) (addr : s.readReg64 .x2 + off = ptr)
    (permission : s.mem.canRead ptr 8 = true)
    (inst : instructions[i.val]! = .ldr .W64 .X64 false (.gpr r) (.Offset .x2 off))
    (allowed : r.toNat ≤ 2 ∨ (9 ≤ r.toNat ∧ r.toNat ≤ 13)) :
    Retires base s [read base (4*i.val) ptr 8] (set s r (s.mem.read64 ptr) next) := by
  refine at_site loaded live i pc ?_ (set_frame allowed) ?_
  · rw [inst]
    change Access.mk s.pc (some (s.readReg64 .x2 + off,8)) = _
    rw [addr,pc]
    rfl
  · rw [inst,load_word _ _ _ _ (addr.symm ▸ permission),addr,normal]

private theorem add_regs (base : Address) (s : State) (d a b : BitVec 5) (next : Address)
    (normal : s.pc + 4#64 = next) :
    (program base).evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      set s d (s.readReg64 (.gpr a) + s.readReg64 (.gpr b)) next := by
  have e := add64 (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b))
  change (AddWithCarry64 (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)) false).1 = _ at e
  change (s.writeReg64 (.gpr d)
    ((AddWithCarry64 (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b) <<< 0) false).1)).advancePC = _
  rw [BitVec.shiftLeft_zero,e]
  exact set_pc_effect _ _ _ _ normal

private def initialized (s : State) : State :=
  set (set s 2 (item s) (s.pc + 4#64)) 1 0#64 (s.pc + 8#64)

private theorem initial_branch {s : State} (entry : Entry s) :
    Retires s.pc s [plain s.pc 0,plain s.pc 4,plain s.pc 8]
      ((initialized s).setPC (if item s = 0#64 then s.pc + 88#64 else s.pc + 12#64)) := by
  let b := s.pc
  let u := set s 2 (item s) (b + 4#64)
  let v := initialized s
  have a : Retires b s [plain b 0] u := by
    apply linear entry.loaded entry.running 0 (BitVec.add_zero _).symm 2 (item s) _ (by decide) rfl
    change (s.writeReg64 .x2 (0#64 ||| (item s <<< 0))).advancePC = _
    simp only [BitVec.shiftLeft_zero,BitVec.zero_or]
    exact set_pc_effect _ _ _ _ rfl
  have c : Retires b u [plain b 4] v := by
    apply linear (s := u) entry.loaded entry.running 1 rfl 1 0 _ (by decide) rfl
    exact set_pc_effect _ _ _ _ (add_offset b 4 4)
  let t := v.setPC (if item s = 0#64 then b + 88#64 else b + 12#64)
  have d : Retires b v [plain b 8] t := by
    apply stationary (s := v) entry.loaded entry.running 2 rfl _ v.pstate rfl
    change (program b).evalInst (.cbz .W64 false .x2 80) v = _
    have ptr : v.readReg64 .x2 = item s := rfl
    have pc : v.pc = b + 8#64 := rfl
    by_cases h : item s = 0#64 <;>
      simp [Program.evalInst,execInstWithSvc,State.readReg,ptr,pc,t,h,State.setPC,State.advancePC,BitVec.add_assoc]
  exact a.trans (c.trans d)

private theorem kind_branch {s u : State} (entry : Entry s) (present : item s ≠ 0#64)
    (pc : u.pc = s.pc + 12#64) (same : u.readReg64 .x2 = item s)
    (mem : u.mem = s.mem) (live : u.status = .Running) :
    ∃ t, Retires s.pc u [read s.pc 12 (item s) 8,plain s.pc 16,plain s.pc 20] t ∧
      t.pc = (if kind s = 1#64 then s.pc + 24#64 else s.pc + 88#64) ∧
      t.readReg64 .x2 = u.readReg64 .x2 ∧ t.readReg64 .x0 = u.readReg64 .x0 ∧
      t.readReg64 .x1 = u.readReg64 .x1 ∧ t.mem = s.mem := by
  let b := s.pc
  have loaded : ImageLoaded b u.mem := mem ▸ entry.loaded
  let v := set u 9 (kind s) (b + 16#64)
  have edge : u.readReg64 .x2 + 0#64 = item s := by rw [BitVec.add_zero,same]
  have readable : u.mem.canRead (item s) 8 = true := mem.symm ▸ entry.kindReadable present
  have a : Retires b u [read b 12 (item s) 8] v := by
    have result := read_meta loaded live 3 9 0 pc (b + 16#64) (item s)
      (by rw [pc]; exact add_offset b 12 4) edge readable rfl (by decide)
    rwa [mem] at result
  let flags := cmpFlags (kind s) 1#64
  let w := (v.setPState flags).setPC (b + 20#64)
  have c : Retires b v [plain b 16] w := by
    apply stationary (s := v) loaded live 4 rfl _ flags rfl
    change (v.setPState flags).setPC (v.pc + 4#64) = _
    rw [show v.pc + 4#64 = b + 20#64 from add_offset b 16 4]
  let t := w.setPC (if kind s = 1#64 then b + 24#64 else b + 88#64)
  have d : Retires b w [plain b 20] t := by
    apply stationary (s := w) loaded live 5 rfl _ w.pstate rfl
    change (if ConditionHolds .NE flags then w.setPC (b + 20#64 + 68#64) else w.advancePC) = _
    rw [compare_ne]
    by_cases h : kind s = 1#64 <;> simp [t,h,w,State.setPC,State.advancePC,BitVec.add_assoc,show w.pc = b + 20#64 from rfl]
  exact ⟨t,a.trans (c.trans d),rfl,rfl,rfl,rfl,mem⟩

private theorem length_branch {s u : State} (entry : Entry s) (present : item s ≠ 0#64)
    (isBytes : kind s = 1#64) (pc : u.pc = s.pc + 24#64)
    (same : u.readReg64 .x2 = item s) (mem : u.mem = s.mem) (live : u.status = .Running) :
    ∃ t, Retires s.pc u [read s.pc 24 (item s + 16#64) 8,plain s.pc 28,plain s.pc 32] t ∧
      t.pc = (if 8 < (length s).toNat then s.pc + 88#64 else s.pc + 36#64) ∧
      t.readReg64 .x2 = u.readReg64 .x2 ∧ t.readReg64 .x0 = u.readReg64 .x0 ∧
      t.readReg64 .x1 = u.readReg64 .x1 ∧ left t = length s ∧ t.mem = s.mem := by
  let b := s.pc
  have loaded : ImageLoaded b u.mem := mem ▸ entry.loaded
  let v := set u 10 (length s) (b + 28#64)
  have readable : u.mem.canRead (item s + 16#64) 8 = true := mem.symm ▸ entry.lengthReadable present isBytes
  have a : Retires b u [read b 24 (item s + 16#64) 8] v := by
    have result := read_meta loaded live 6 10 16 pc (b + 28#64) (item s + 16#64)
      (by rw [pc]; exact add_offset b 24 4) (by rw [same]; rfl) readable rfl (by decide)
    rwa [mem] at result
  let flags := cmpFlags (length s) 8#64
  let w := (v.setPState flags).setPC (b + 32#64)
  have c : Retires b v [plain b 28] w := by
    apply stationary (s := v) loaded live 7 rfl _ flags rfl
    change (v.setPState flags).setPC (v.pc + 4#64) = _
    rw [show v.pc + 4#64 = b + 32#64 from add_offset b 28 4]
  let t := w.setPC (if 8 < (length s).toNat then b + 88#64 else b + 36#64)
  have d : Retires b w [plain b 32] t := by
    apply stationary (s := w) loaded live 8 rfl _ w.pstate rfl
    change (if ConditionHolds .HI flags then w.setPC (b + 32#64 + 56#64) else w.advancePC) = _
    rw [compare_hi]
    by_cases h : 8 < (length s).toNat <;> simp [t,h,w,State.setPC,State.advancePC,BitVec.add_assoc,show w.pc = b + 32#64 from rfl]
  exact ⟨t,a.trans (c.trans d),rfl,rfl,rfl,rfl,rfl,mem⟩

private def payloadTrace (s : State) : List Access :=
  let b := s.pc
  [read b 36 (item s + 8#64) 8,plain b 40,plain b 44,plain b 48,plain b 52,plain b 56] ++
    if length s = 0#64 then [plain b 84,plain b 88]
    else [read b 60 (payloadAddress s) 1,plain b 64] ++
      if s.mem.read8 (payloadAddress s) = 0#8 then [plain b 88]
      else loopTrace b (payloadAddress s) (length s).toNat

private theorem payload_head {s u : State} (entry : Entry s) (valid : parsedBytes s)
    (pc : u.pc = s.pc + 36#64) (ptr : u.readReg64 .x2 = item s)
    (start : u.readReg64 .x0 = scratch s) (len : left u = length s)
    (ok : u.readReg64 .x1 = 0#64) (mem : u.mem = s.mem) (live : u.status = .Running) :
    ∃ t, Retires s.pc u [read s.pc 36 (item s + 8#64) 8,plain s.pc 40,plain s.pc 44,
      plain s.pc 48,plain s.pc 52,plain s.pc 56] t ∧
      t.pc = (if length s = 0#64 then s.pc + 84#64 else s.pc + 60#64) ∧ t.mem = s.mem ∧
      cursor t = payloadAddress s ∧ left t = length s ∧ t.readReg64 .x0 = 0#64 ∧
      t.readReg64 .x1 = 0#64 := by
  let base := s.pc
  have loaded : ImageLoaded base u.mem := mem ▸ entry.loaded
  let s1 := set u 11 (payloadOffset s) (base + 40#64)
  have readAccess : u.mem.canRead (item s + 8#64) 8 = true := mem.symm ▸ entry.offsetReadable valid
  have r1 : Retires base u [read base 36 (item s + 8#64) 8] s1 := by
    have e := read_meta loaded live 9 11 8 pc (base + 40#64) (item s + 8#64)
      (by rw [pc]; exact add_offset base 36 4) (by rw [ptr]; rfl) readAccess rfl (by decide)
    rwa [mem] at e
  let s2 := set s1 12 9408 (base + 44#64)
  have r2 : Retires base s1 [plain base 40] s2 := by
    apply linear (s := s1) loaded live 10 rfl 12 9408 _ (by decide) rfl
    exact set_pc_effect _ _ _ _ (add_offset base 40 4)
  let s3 := set s2 12 (scratch s + 9408#64) (base + 48#64)
  have r3 : Retires base s2 [plain base 44] s3 := by
    apply linear (s := s2) loaded live 11 rfl 12 _ _ (by decide) rfl
    have e := add_regs base s2 12 0 12 (base + 48#64) (add_offset base 44 4)
    change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 12) .x0 (.gpr 12) .LSL 0) s2 =
      set s2 12 (u.readReg64 .x0 + 9408#64) (base + 48#64) at e
    rwa [start] at e
  let s4 := set s3 12 (payloadAddress s) (base + 52#64)
  have r4 : Retires base s3 [plain base 48] s4 := by
    apply linear (s := s3) loaded live 12 rfl 12 _ _ (by decide) rfl
    exact add_regs base s3 12 12 11 (base + 52#64) (add_offset base 48 4)
  let s5 := set s4 0 0 (base + 56#64)
  have r5 : Retires base s4 [plain base 52] s5 := by
    apply linear (s := s4) loaded live 13 rfl 0 0 _ (by decide) rfl
    exact set_pc_effect _ _ _ _ (add_offset base 52 4)
  let t := s5.setPC (if length s = 0#64 then base + 84#64 else base + 60#64)
  have r6 : Retires base s5 [plain base 56] t := by
    apply stationary (s := s5) loaded live 14 rfl _ s5.pstate rfl
    change (program base).evalInst (.cbz .W64 false (.gpr 10) 28) s5 = _
    have count : s5.readReg64 (.gpr 10#5) = length s := len
    have pc : s5.pc = base + 56#64 := rfl
    by_cases h : length s = 0#64 <;>
      simp [Program.evalInst,execInstWithSvc,State.readReg,count,pc,t,h,State.setPC,State.advancePC,BitVec.add_assoc]
  exact ⟨t,r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6)))),rfl,mem,rfl,len,rfl,ok⟩

private theorem first_byte {s u : State} (entry : Entry s) (valid : parsedBytes s) (nz : length s ≠ 0#64)
    (live : u.status = .Running) (pc : u.pc = s.pc + 60#64)
    (mem : u.mem = s.mem) (addr : cursor u = payloadAddress s) :
    ∃ t, Retires s.pc u [read s.pc 60 (payloadAddress s) 1,plain s.pc 64] t ∧
      t.pc = (if s.mem.read8 (payloadAddress s) = 0#8 then s.pc + 88#64 else s.pc + 68#64) ∧
      t.mem = s.mem ∧ cursor t = cursor u ∧ left t = left u ∧
      t.readReg64 .x0 = u.readReg64 .x0 ∧ t.readReg64 .x1 = u.readReg64 .x1 := by
  let base := s.pc
  let byte := s.mem.read8 (payloadAddress s)
  let v := set u 13 (byte.zeroExtend 64) (base + 64#64)
  have loaded : ImageLoaded base u.mem := mem ▸ entry.loaded
  have size : 0 < (dataRegion s).size := by
    change 0 < (length s).toNat
    have neq : (length s).toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
    omega
  have permit : u.mem.canRead (cursor u) 1 = true := by
    rw [mem,addr]
    simpa using entry.inputReadable valid 0 size
  have a : Retires base u [read base 60 (payloadAddress s) 1] v := by
    refine at_site loaded live 15 pc ?_ (set_frame (by decide)) ?_
    · change Access.mk u.pc (some (cursor u + 0#64,1)) = _
      rw [pc,BitVec.add_zero,addr]
      rfl
    · change (program base).evalInst (.ldr .W32 .B8 false (.gpr 13) (.Offset (.gpr 12) 0)) u = _
      simp only [Program.evalInst,execInstWithSvc,execLdr,checkAddrSPAligned,AddrMode.baseReg,
        checkRegSPAligned,evalAddrMode,show (0 : Address) = 0#64 from rfl,BitVec.add_zero,
        MemWidth.bytes,permit,Bool.not_true,Bool.false_eq_true,if_false,Memory.readSized]
      have value : u.mem.read8 (cursor u) = byte := by rw [mem,addr]
      change (u.writeReg .W32 (.gpr 13) ((u.mem.read8 (cursor u)).zeroExtend 64)).advancePC = v
      rw [value]
      simpa [v,set,State.writeReg,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,
        BitVec.setWidth_setWidth_of_le] using
        (set_pc_effect u 13 (byte.zeroExtend 64) (base + 64#64) (by rw [pc]; exact add_offset base 60 4))
  let t := v.setPC (if byte = 0#8 then base + 88#64 else base + 68#64)
  have c : Retires base v [plain base 64] t := by
    apply stationary (s := v) loaded live 16 rfl _ v.pstate rfl
    change (program base).evalInst (.cbz .W32 false (.gpr 13) 24) v = _
    have test : v.readReg32 (.gpr 13#5) = byte.zeroExtend 32 := by
      change (byte.zeroExtend 64).truncate 32 = _
      simp [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
    have z : byte.zeroExtend 32 = 0#32 ↔ byte = 0#8 := by
      constructor
      · intro h
        apply BitVec.eq_of_toNat_eq
        have eq := congrArg BitVec.toNat h
        simpa [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32)] using eq
      · intro h; rw [h]; rfl
    have z64 : (byte.zeroExtend 32).setWidth 64 = 0#64 ↔ byte = 0#8 := by
      constructor
      · intro h
        apply BitVec.eq_of_toNat_eq
        have eq := congrArg BitVec.toNat h
        simpa only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), BitVec.zeroExtend,
          BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 32),show (0#64).toNat = 0 from rfl] using eq
      · intro h; rw [h]; rfl
    have nextPC : v.pc = base + 64#64 := rfl
    have z8 : byte.setWidth 64 = 0#64 ↔ byte = 0#8 := by
      constructor
      · intro h
        apply BitVec.eq_of_toNat_eq
        simpa only [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64),show (0#64).toNat = 0 from rfl]
          using congrArg BitVec.toNat h
      · intro h; rw [h]; rfl
    by_cases h : byte = 0#8 <;>
      simp [Program.evalInst,execInstWithSvc,State.readReg,test,z,z64,z8,nextPC,t,h,State.setPC,
        State.advancePC,BitVec.add_assoc]
  exact ⟨t,a.trans c,rfl,mem,rfl,rfl,rfl,rfl⟩

private theorem payload_run {s u : State} (entry : Entry s) (valid : parsedBytes s)
    (live : u.status = .Running) (pc : u.pc = s.pc + 36#64) (ptr : u.readReg64 .x2 = item s)
    (start : u.readReg64 .x0 = scratch s) (len : left u = length s)
    (ok : u.readReg64 .x1 = 0#64) (mem : u.mem = s.mem) :
    ∃ t, Retires s.pc u (payloadTrace s) t ∧
      t.pc = link u ∧ t.readReg64 .x0 = returnedValue s ∧ t.readReg64 .x1 = returnedStatus s := by
  obtain ⟨v,head,whereV,mV,ptrV,lenV,accV,okV⟩ := payload_head entry valid pc ptr start len ok mem live
  have loadedV : ImageLoaded s.pc v.mem := mV ▸ entry.loaded
  have liveV : v.status = .Running := (congrArg State.status head.preserves.ambient).trans live
  rcases valid with ⟨present,bytes,bound⟩
  have fits : ¬8 < (length s).toNat := by omega
  by_cases empty : length s = 0#64
  · obtain ⟨t,tail,ret,success,num⟩ := done loadedV liveV (by simpa [empty] using whereV)
    refine ⟨t,by simpa [payloadTrace,empty] using head.trans tail, ret.trans head.preserves.link, ?_, ?_⟩
    · rw [num,accV]
      simp [returnedValue,result,reference,present,bytes,fits,empty]
    · rw [success]
      simp [returnedStatus,result,reference,present,bytes,fits,empty]
  · obtain ⟨w,check,whereW,mW,ptrW,lenW,accW,okW⟩ :=
      first_byte entry ⟨present,bytes,bound⟩ empty liveV (by simpa [empty] using whereV) mV ptrV
    have run := head.trans check
    have loadedW : ImageLoaded s.pc w.mem := mW ▸ entry.loaded
    have liveW : w.status = .Running := (congrArg State.status run.preserves.ambient).trans live
    have count : (length s).toNat ≠ 0 := fun h => empty (BitVec.eq_of_toNat_eq h)
    have bytesShape : payload s = s.mem.read8 (payloadAddress s) ::
        Discv5.Copy.ARM64.readBytes s.mem (payloadAddress s + 1#64) ((length s).toNat - 1) := by
      have eq : (length s).toNat = ((length s).toNat - 1) + 1 := by omega
      change Discv5.Copy.ARM64.readBytes _ _ (length s).toNat = _
      exact (congrArg (Discv5.Copy.ARM64.readBytes s.mem (payloadAddress s)) eq).trans rfl
    by_cases z : s.mem.read8 (payloadAddress s) = 0#8
    · let t := w.setPC (link w)
      have tail : Retires s.pc w [plain s.pc 88] t := ret_at loadedW liveW (by simpa [z] using whereW)
      refine ⟨t,by simpa [payloadTrace,empty,z,List.append_assoc] using run.trans tail,
        run.preserves.link, ?_, ?_⟩
      · change w.readReg64 .x0 = _
        rw [accW,accV]
        simp [returnedValue,result,reference,present,bytes,fits,empty,bytesShape,z]
      · change w.readReg64 .x1 = _
        rw [okW,okV]
        simp [returnedStatus,result,reference,present,bytes,fits,empty,bytesShape,z]
    · have cursor_eq := ptrW.trans ptrV
      have readable : ∀ i < (length s).toNat,
          w.mem.canRead (cursor w + BitVec.ofNat 64 i) 1 = true := by
        rw [cursor_eq,mW]
        exact entry.inputReadable ⟨present,bytes,bound⟩
      obtain ⟨t,tail,ret,success,num⟩ := loop (s := w) (length s).toNat bound loadedW liveW
        (by simpa [count,z] using whereW)
        (by rw [lenW,lenV]; simp [BitVec.ofNat_toNat]) readable
      rw [cursor_eq] at tail
      refine ⟨t,by simpa [payloadTrace,empty,z,List.append_assoc] using run.trans tail,
        ret.trans run.preserves.link, ?_, ?_⟩
      · rw [num,accW,accV,mW,cursor_eq]
        have limit : (payload s |>.map UInt8.ofBitVec).length ≤ 8 := by
          rw [List.length_map,Discv5.Copy.ARM64.readBytes_length]
          exact bound
        have h := Discv5.LoadBE.accumulate_matches_reference _ limit
        have valEq : Discv5.LoadBE.accumulate 0 (payload s |>.map UInt8.ofBitVec) =
            BitVec.ofNat 64 (Discv5.LoadBE.reference (payload s |>.map UInt8.ofBitVec)) := by
          rw [← h]
          simp [BitVec.ofNat_toNat]
        change Discv5.LoadBE.accumulate 0 (payload s |>.map UInt8.ofBitVec) = _
        rw [valEq]
        simp [returnedValue,result,reference,present,bytes,fits,empty,bytesShape,z]
      · rw [success]
        simp [returnedStatus,result,reference,present,bytes,fits,empty,bytesShape,z]

theorem replay {s : State} (entry : Entry s) :
    ∃ t, Retires s.pc s (callTrace s) t ∧ t.pc = link s ∧
      t.readReg64 .x0 = returnedValue s ∧ t.readReg64 .x1 = returnedStatus s := by
  let b := s.pc
  let u := (initialized s).setPC (if item s = 0#64 then b + 88#64 else b + 12#64)
  have first : Retires b s [plain b 0,plain b 4,plain b 8] u := initial_branch entry
  by_cases present : item s = 0#64
  · have pc : u.pc = b + 88#64 := by simp [u,present,State.setPC]
    let t := u.setPC (link u)
    have rest : Retires b u [plain b 88] t := ret_at entry.loaded entry.running pc
    refine ⟨t,by simpa [callTrace,present,b] using first.trans rest,rfl,?_,?_⟩
    · change scratch s = _
      simp [returnedValue,present]
    · change 0#64 = _
      simp [returnedStatus,result,reference,present]
  · have pc : u.pc = b + 12#64 := by simp [u,present,State.setPC]
    obtain ⟨v,check,whereV,ptrV,accV,okV,memV⟩ :=
      kind_branch entry present pc (show u.readReg64 .x2 = item s from rfl) rfl entry.running
    have run := first.trans check
    have liveV : v.status = .Running := (congrArg State.status run.preserves.ambient).trans entry.running
    have loadedV : ImageLoaded b v.mem := memV ▸ entry.loaded
    by_cases bytes : kind s = 1#64
    · obtain ⟨w,checkLen,whereW,ptrW,accW,okW,lenW,memW⟩ := length_branch entry present bytes
        (by simpa [bytes] using whereV) ptrV memV liveV
      have whole := run.trans checkLen
      have liveW : w.status = .Running := (congrArg State.status whole.preserves.ambient).trans entry.running
      have loadedW : ImageLoaded b w.mem := memW ▸ entry.loaded
      by_cases tooLong : 8 < (length s).toNat
      · let t := w.setPC (link w)
        have rest : Retires b w [plain b 88] t := ret_at loadedW liveW (by simpa [tooLong] using whereW)
        refine ⟨t,by simpa [callTrace,present,bytes,tooLong,b,List.append_assoc] using whole.trans rest,
          whole.preserves.link,?_,?_⟩
        · change w.readReg64 .x0 = _
          rw [accW,accV]
          change scratch s = _
          simp [returnedValue,tooLong]
        · change w.readReg64 .x1 = _
          rw [okW,okV]
          change 0#64 = _
          simp [returnedStatus,result,reference,present,tooLong]
      · obtain ⟨t,tail,ret,num,ok⟩ := payload_run entry ⟨present,bytes,by omega⟩ liveW
          (by simpa [tooLong] using whereW) (ptrW.trans ptrV) (accW.trans accV) lenW (okW.trans okV) memW
        exact ⟨t,by simpa [callTrace,payloadTrace,present,bytes,tooLong,b,List.append_assoc] using whole.trans tail,
          ret.trans whole.preserves.link,num,ok⟩
    · let t := v.setPC (link v)
      have rest : Retires b v [plain b 88] t := ret_at loadedV liveV (by simpa [bytes] using whereV)
      refine ⟨t,by simpa [callTrace,present,bytes,b,List.append_assoc] using run.trans rest,
        run.preserves.link,?_,?_⟩
      · change v.readReg64 .x0 = _
        rw [accV]
        change scratch s = _
        simp [returnedValue,bytes]
      · change v.readReg64 .x1 = _
        rw [okV]
        change 0#64 = _
        simp [returnedStatus,result,reference,present,bytes]

end Discv5.ItemUInt.ARM64
