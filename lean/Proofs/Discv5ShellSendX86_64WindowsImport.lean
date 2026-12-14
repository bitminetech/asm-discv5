import Proofs.Discv5ShellSendX86_64WindowsScratch

namespace Discv5.ShellSend.X86_64.Windows

open X86

theorem transfer_replay {api g table socket act s u}
    (entry : ScopedEntry api g table socket act s)
    (name : Import) (phase : Phase) (live : u.ms = none) (stable : Frame api s u)
    (pc : u.rip = s.rip + BitVec.ofNat 64 (callOffset name)) (sp : u.regs.rsp = localSP s) :
    let t := transfer u s.rip api name
    Replay api g table socket s.rip (continuation s) phase u (importTrace s name) [] phase t ∧
      t.regs.rsp = s.regs.rsp - 240 ∧ t.mem.readSize .q t.regs.rsp = returnPC s.rip name ∧
      Frame api s t ∧ Unchanged s u t := by
  have pushed : u.regs.rsp - 8 = s.regs.rsp - 240 := transfer_stack s u api name sp
  have within (i : Nat) (hi : i < 8) :
      (frame s.regs.rsp).Contains (u.regs.rsp - 8 + BitVec.ofNat 64 i) := by
    rw [pushed]
    simpa only [BitVec.add_zero] using stack_span entry (n := 240) (off := 0) (i := i) (by decide) (by omega)
  obtain ⟨t, replay, eq, keep, ret⟩ := entry.reachesBoundImport name live stable pc within phase
  subst t
  rw [pc, pushed] at replay
  exact ⟨replay, pushed, ret, keep, transfer_unchanged entry sp name⟩

theorem native_result (c : Volatile) (status : BitVec 32) (u : Cpu) :
    (nativeReturn c status u).regs.rax.truncate 32 = status := by
  change (c.rax.extractLsb' 32 32 ++ status).truncate 32 = status
  exact BitVec.setWidth_append_eq_right

theorem native_sp_back {s v : Cpu} (sp : v.regs.rsp = s.regs.rsp - 240) :
    v.regs.rsp + 8 = localSP s := by
  rw [sp, localSP, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem native_return_preserved {api g table socket act s u}
    (entry : ScopedEntry api g table socket act s)
    (stable : Frame api s u) (saved : Linux.Saved s u) (event : Linux.encodeEvent s u {})
    (sp : u.regs.rsp = s.regs.rsp - 240) (c : Volatile) (status : BitVec 32) :
    let v := nativeReturn c status u
    Frame api s v ∧ Linux.Saved s v ∧ Linux.encodeEvent s v {} :=
  (home_unchanged entry sp c status).preserved entry stable saved event

end Discv5.ShellSend.X86_64.Windows
