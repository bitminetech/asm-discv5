import ImportedProofs.Secp256k1Sign.RecordCryptoArgsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1Sign.Supplier (remap Writes status)

set_option maxRecDepth 46000
set_option maxHeartbeats 14000000

def keyCompare : Instr := ⟨.bin .cmp .d (.reg .rax) (.imm 4),3⟩
def keySkip : Instr := ⟨.jcc .ne 2,2⟩
def keyAdjust : Instr := ⟨.shift .shr .d (.reg .rax) (.imm8 1),2⟩
def keyTest : Instr := ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩
def keyExit : Instr := ⟨.jcc .ne 105,2⟩

theorem compact_status {m n p rc answer} (h : Writes m n p rc answer) :
    rc = 0 ∨ rc = 2 ∨ rc = 4 ∨ rc = 22 ∨ rc = 23 := by
  have eq := h.code
  unfold remap at eq
  split at eq
  · exact .inr (.inr (.inl (by assumption)))
  cases answer with
  | ok _ => exact .inl eq
  | error e =>
    cases e <;> simp only [status] at eq <;> rw [eq] <;> decide

def normalize (rc : Val) : List Instr :=
  [keyCompare,keySkip] ++ if rc = 4 then [keyAdjust] else []

variable {s : Cpu} {base : Val}

theorem key_compare (live : s.ms = none) (small : s.regs.rax.toNat ≤ 23) :
    let t := step keyCompare s
    t.rip = s.rip + 3 ∧ t.regs = s.regs ∧ t.ms = none ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧
      Cc.ne.eval t.flags = decide (s.regs.rax ≠ 4) := by
  rw [keyCompare,step_cmp_reg_imm .d .rax 4 live]
  refine ⟨rfl,rfl,live,rfl,rfl,?_⟩
  change (!(Value.trunc .d (Value.trunc .d (Value.trunc .d s.regs.rax - 4)) == 0#64)) = _
  have finite : ∀ v : Fin 24,
      (!(Value.trunc .d (Value.trunc .d (Value.trunc .d (BitVec.ofNat 64 v.val) - 4)) == 0#64)) =
        decide (BitVec.ofNat 64 v.val ≠ 4) := by decide +kernel
  have check := finite ⟨s.regs.rax.toNat,by omega⟩
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using check

theorem key_adjust (live : s.ms = none) (rc : s.regs.rax = 4) :
    let t := step keyAdjust s
    t.rip = s.rip + 2 ∧ t.regs = s.regs.set .rax 2 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.flags.df = s.flags.df := by
  rw [keyAdjust,step_shift_reg_nonzero .shr .d .rax 1 live (by decide)]
  refine ⟨rfl,?_,live,rfl,rfl⟩
  simp only [Cpu.getReg,Regs.get,rc]
  rfl

theorem normalized (live : s.ms = none) (small : s.regs.rax.toNat ≤ 23)
    (target : canonical (s.rip + 7) = true) :
    let t := execute (normalize s.regs.rax) s
    t.rip = s.rip + 7 ∧ t.regs = s.regs.set .rax (remap s.regs.rax) ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.flags.df = s.flags.df := by
  let c := step keyCompare s
  obtain ⟨ip,regs,ok,mem,df,cond⟩ := key_compare live small
  have dst : c.rip + BitVec.ofNat 64 2 + 2 = s.rip + 7 := by simp [c,ip,BitVec.add_assoc]
  have skip := step_jcc (len := 2) .ne 2 ok (fun _ => dst.symm ▸ target)
  have same (r : Regs) : r.set .rax r.rax = r := by cases r; rfl
  by_cases h : s.regs.rax = 4
  · simp only [normalize,if_pos h,List.cons_append,List.nil_append,
      execute,List.foldl_cons,List.foldl_nil,keySkip,skip,cond,decide_eq_false (not_not.mpr h),
      Bool.false_eq_true,if_false]
    let u := {c with rip := c.rip + BitVec.ofNat 64 2}
    have key : u.regs.rax = 4 := by change c.regs.rax = 4;rw [show c.regs = _ from regs,h]
    obtain ⟨ip',regs',ok',mem',df'⟩ := key_adjust (s := u) ok key
    rw [remap,if_pos (show s.regs.rax = 4#64 from h)]
    exact ⟨ip'.trans dst,regs'.trans (congrArg (fun r : Regs => r.set .rax 2) regs),
      ok',mem'.trans mem,df'.trans df⟩
  · simp only [normalize,if_neg h,List.append_nil,execute,List.foldl_cons,List.foldl_nil,keySkip,
      skip,cond,decide_eq_true h,if_true,remap,if_neg (show s.regs.rax ≠ 4#64 from h),same]
    exact ⟨dst,regs,ok,mem,df⟩

theorem key_test (live : s.ms = none) (small : s.regs.rax.toNat ≤ 23) :
    let t := step keyTest s
    t.rip = s.rip + 2 ∧ t.regs = s.regs ∧ t.ms = none ∧ t.mem = s.mem ∧ t.flags.df = s.flags.df ∧
      Cc.ne.eval t.flags = decide (s.regs.rax ≠ 0) := by
  rw [keyTest,step_test_reg_reg .d .rax .rax live,BitVec.and_self]
  refine ⟨rfl,rfl,live,rfl,rfl,?_⟩
  change (!(Value.trunc .d (Value.trunc .d (Value.trunc .d s.regs.rax)) == 0#64)) = _
  have finite : ∀ v : Fin 24,
      (!(Value.trunc .d (Value.trunc .d (Value.trunc .d (BitVec.ofNat 64 v.val))) == 0#64)) =
        decide (BitVec.ofNat 64 v.val ≠ 0) := by decide +kernel
  have check := finite ⟨s.regs.rax.toNat,by omega⟩
  simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using check

def statusOps (rc : Val) := normalize rc ++ [keyTest,keyExit]

theorem status_branch (pc : s.rip = base + 211) (live : s.ms = none) (small : s.regs.rax.toNat ≤ 23)
    (mid : canonical (base + 218) = true) (exit : canonical (base + 327) = true) :
    let t := execute (statusOps s.regs.rax) s
    let rc := remap s.regs.rax
    t.rip = base + (if rc = 0 then 222 else 327) ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = s.regs.set .rax rc ∧ t.flags.df = s.flags.df := by
  let u := execute (normalize s.regs.rax) s
  have next : s.rip + 7 = base + 218 := by rw [pc,BitVec.add_assoc];rfl
  obtain ⟨ip,regs,ok,mem,df⟩ := normalized live small (next.symm ▸ mid)
  have rc : u.regs.rax = remap s.regs.rax := by rw [show u.regs = _ from regs];rfl
  have bounded : u.regs.rax.toNat ≤ 23 := by
    rw [rc,remap];split
    · decide
    · exact small
  obtain ⟨ip',regs',ok',mem',df',cond⟩ := key_test ok bounded
  let t := step keyTest u
  have dst : t.rip + BitVec.ofNat 64 2 + 105 = base + 327 := by
    rw [show t.rip = _ from ip',ip,next]
    simp [BitVec.add_assoc]
  have last : execute (statusOps s.regs.rax) s = step keyExit t := by
    simp only [statusOps,execute,List.foldl_append,List.foldl_cons,List.foldl_nil,u,t]
  dsimp only
  rw [last,keyExit,step_jcc .ne 105 ok' (fun _ => dst.symm ▸ exit),cond,show u.regs.rax = _ from rc]
  by_cases success : remap s.regs.rax = 0
  · simp only [if_pos success,decide_eq_false (not_not.mpr success),Bool.false_eq_true,if_false]
    refine ⟨?_,ok',mem'.trans mem,regs'.trans regs,df'.trans df⟩
    change t.rip + 2 = _
    rw [show t.rip = _ from ip',ip,next]
    simp [BitVec.add_assoc]
  · simp only [if_neg success,decide_eq_true success,if_true]
    exact ⟨dst,ok',mem'.trans mem,regs'.trans regs,df'.trans df⟩


theorem status_events (live : s.ms = none) (small : s.regs.rax.toNat ≤ 23)
    (target : canonical (s.rip + 7) = true) :
    parentTrace (statusOps s.regs.rax) s =
    [(s.rip,keyCompare,[]),(s.rip+3,keySkip,[])] ++
      (if s.regs.rax = 4 then [(s.rip+5,keyAdjust,[])] else []) ++
      [(s.rip+7,keyTest,[]),(s.rip+9,keyExit,[])] := by
  obtain ⟨ip,regs,ok,mem,df,cond⟩ := key_compare live small
  let c := step keyCompare s
  have dst : c.rip + BitVec.ofNat 64 2 + 2 = s.rip + 7 := by simp [c,ip,BitVec.add_assoc]
  have jump := step_jcc (len := 2) .ne 2 ok (fun _ => dst.symm ▸ target)
  have actual : step keySkip c = if decide (s.regs.rax ≠ 4) then
      {c with rip := c.rip + BitVec.ofNat 64 2 + 2} else {c with rip := c.rip + BitVec.ofNat 64 2} := by
    rw [keySkip,jump,cond];split <;> rfl
  by_cases adjust : s.regs.rax = 4
  · let u := {c with rip := c.rip + BitVec.ofNat 64 2}
    have key : u.regs.rax = 4 := by change c.regs.rax = 4;rw [show c.regs = _ from regs,adjust]
    have moved := key_adjust (s := u) ok key
    have split : step keySkip (step keyCompare s) = u := by
      rw [show step keyCompare s = c from rfl,actual,if_neg (by simp [adjust])]
    have endPC := (key_test moved.2.2.1 (by rw [moved.2.1];exact (by decide : (2#64).toNat ≤ 23))).1
    simp only [statusOps,normalize,if_pos adjust,List.cons_append,List.nil_append,parentTrace,
      split,endPC,moved.1,ip]
    have here : u.rip = s.rip + 5 := by simp [u,c,ip,BitVec.add_assoc]
    rw [here]
    simp only [BitVec.add_assoc]
    rfl
  · let u := {c with rip := c.rip + BitVec.ofNat 64 2 + 2}
    have split : step keySkip (step keyCompare s) = u := by
      rw [show step keyCompare s = c from rfl,actual,if_pos (decide_eq_true adjust)]
    have endPC := (key_test (s := u) ok (by change c.regs.rax.toNat ≤ 23;rw [show c.regs = _ from regs];exact small)).1
    have here : u.rip = s.rip + 7 := dst
    simp only [statusOps,normalize,if_neg adjust,List.cons_append,List.nil_append,parentTrace,
      split,endPC,here,ip,BitVec.add_assoc]
    rfl

theorem status_decode (l : LinkLayout) :
    [211,214,216,218,220].map (decodeAt l) =
      [keyCompare,keySkip,keyAdjust,keyTest,keyExit].map some := by
  cases l <;> decide +kernel

end Discv5.RecordBuild.X86_64
