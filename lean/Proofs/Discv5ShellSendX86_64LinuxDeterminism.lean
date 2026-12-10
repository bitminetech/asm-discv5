import Proofs.Discv5ShellSendX86_64LinuxExecute

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4000
set_option maxHeartbeats 3500000

theorem offsets_unique : ∀ i j : Site, offset i = offset j → i = j := by decide +kernel

theorem same_site {base : Val} {i j : Site} (h : pcAt base i = pcAt base j) : i = j := by
  change base + BitVec.ofNat 64 (offset i) = base + BitVec.ofNat 64 (offset j) at h
  have n := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp h)
  have a := byte_within i
  have b := byte_within j
  change offset i + width i ≤ 160 at a
  change offset j + width j ≤ 160 at b
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset i < 2^64 by omega),
    Nat.mod_eq_of_lt (show offset j < 2^64 by omega)] at n
  exact offsets_unique i j n

theorem child_not_caller (base : Val) (i : Site) : childBase base ≠ pcAt base i := by
  intro h
  change base - 784#64 = base + BitVec.ofNat 64 (offset i) at h
  rw [BitVec.sub_eq_add_neg] at h
  have n := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp h)
  have m := byte_within i
  change offset i + width i ≤ 160 at m
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset i < 2^64 by omega)] at n
  change 18446744073709550832 = offset i at n
  omega

theorem trap_not_user {s : Cpu} {i : Site} {base : Val} {instr : Instr}
    (pc : s.rip = pcAt base i) (trap : s.rip = pcAt base trapSite)
    (user : decode (fetch s (width i)) = some (.user instr))
    (system : decode (fetch s 2) = some .sendTrap) : False := by
  have same := same_site (pc.symm.trans trap)
  subst i
  change decode (fetch s 2) = some (.user instr) at user
  rw [system] at user
  cases user

theorem Replay.cut {c base stop s mid t pre trace early effects}
    (a : Replay c base stop s pre early mid) (b : Replay c base stop s trace effects t)
    (finished : t.rip = stop) :
    ∃ after later, Replay c base stop mid after later t ∧ trace = pre ++ after ∧ effects = early ++ later := by
  induction a generalizing t trace effects with
  | done => exact ⟨trace, effects, b, rfl, rfl⟩
  | ordinary i instr live running pc bytes decoded retired tail ih =>
    cases b with
    | done => exact False.elim (running finished)
    | ordinary j other alive going pc' bytes' decoded' retired' next =>
      have same := same_site (pc.symm.trans pc')
      subst j
      rw [decoded] at decoded'
      obtain rfl := Native.user.inj (Option.some.inj decoded')
      rw [retired] at retired'
      subst_vars
      obtain ⟨after, later, run, eq, fx⟩ := ih next rfl
      exact ⟨after, later, run, congrArg (List.cons _) eq, fx⟩
    | child pc' _ _ _ => exact False.elim (child_not_caller base i (pc'.symm.trans pc))
    | syscall _ _ pc' _ trap _ => exact False.elim (trap_not_user pc pc' decoded trap)
  | child pc running reached tail ih =>
    cases b with
    | done => exact False.elim (running finished)
    | ordinary j _ _ _ pc' _ _ _ _ =>
      exact False.elim (child_not_caller base j (pc.symm.trans pc'))
    | child _ _ reached' next =>
      obtain ⟨rfl, rfl⟩ := Discv5.ShellSockaddr.X86_64.Completed.unique reached reached'
      obtain ⟨after, later, run, eq, fx⟩ := ih next finished
      exact ⟨after, later, run, by rw [eq, List.append_assoc], fx⟩
    | syscall _ _ pc' _ _ _ =>
      exact False.elim (child_not_caller base trapSite (pc.symm.trans pc'))
  | syscall live running pc bytes decoded tail ih =>
    cases b with
    | done => exact False.elim (running finished)
    | ordinary i _ _ _ pc' _ user _ _ => exact False.elim (trap_not_user pc' pc user decoded)
    | child pc' _ _ _ => exact False.elim (child_not_caller base trapSite (pc'.symm.trans pc))
    | syscall _ _ _ _ _ next =>
      obtain ⟨after, later, run, eq, fx⟩ := ih next finished
      exact ⟨after, later, run, congrArg (List.cons _) eq, congrArg (List.cons _) fx⟩

theorem Replay.stopped {c base stop s t trace effects} (run : Replay c base stop s trace effects t)
    (ret : s.rip = stop) : t = s ∧ trace = [] ∧ effects = [] := by
  cases run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ordinary _ _ _ running _ _ _ _ _ => exact False.elim (running ret)
  | child _ running _ _ => exact False.elim (running ret)
  | syscall _ running _ _ _ _ => exact False.elim (running ret)

theorem Finished.unique {c s t u trace other effects next}
    (run : Finished c s t trace effects) (again : Finished c s u other next) :
    u = t ∧ other = trace ∧ next = effects := by
  obtain ⟨remaining, later, suffix, theTrace, theseEffects⟩ := run.1.cut again.1 again.2
  obtain ⟨rfl, rfl, rfl⟩ := suffix.stopped run.2
  exact ⟨rfl, by simpa using theTrace, by simpa using theseEffects⟩

theorem child_segment_cut {s start mid finish xs ys}
    (before : ChildSegment s start xs mid)
    (after : Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81) start ys finish) :
    ∃ rest, Discv5.ShellSockaddr.X86_64.Completed .linux (childBase s.rip) (s.rip + 81) mid rest finish ∧
      ys = xs ++ rest := by
  induction before generalizing ys finish with
  | nil => exact ⟨ys, after, rfl⟩
  | next live running fetched steps ih =>
    cases after with
    | returned stopped => exact False.elim (running stopped)
    | next _ _ same tail =>
      rw [fetched] at same
      obtain rfl := Option.some.inj same
      obtain ⟨rest, returned, eq⟩ := ih tail
      exact ⟨rest, returned, congrArg (List.cons _) eq⟩

theorem Prefix.bounded {c s t u before actual first effects}
    (pre : Prefix c s u before first) (endRun : Finished c s t actual effects)
    (away : childBase s.rip ≠ continuation s) :
    before.length ≤ actual.length := by
  cases pre with
  | caller run =>
    obtain ⟨after, _, _, eq, _⟩ := run.cut endRun.1 endRun.2
    rw [eq, List.length_append]
    omega
  | child run entered child =>
    obtain ⟨after, later, suffix, eq, _⟩ := run.cut endRun.1 endRun.2
    cases suffix with
    | done =>
      exact False.elim (away (entered.symm.trans endRun.2))
    | ordinary i _ _ _ pc _ _ _ _ =>
      exact False.elim (child_not_caller s.rip i (entered.symm.trans pc))
    | syscall _ _ pc _ _ _ =>
      exact False.elim (child_not_caller s.rip trapSite (entered.symm.trans pc))
    | child _ _ completed _ =>
      obtain ⟨_, _, childEq⟩ := child_segment_cut child completed
      rw [eq, childEq]
      simp only [List.length_append, List.length_map]
      omega

end Discv5.ShellSend.X86_64.Linux
