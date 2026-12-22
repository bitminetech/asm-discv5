import ImportedProofs.Secp256k1Sign.StepGuardX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

variable {s : Cpu} {base : Val}

theorem Kept.counter {t : Cpu} (h : Kept s t) : eventCount t = eventCount s := by
  unfold eventCount
  rw [h.memory,h.regs]
  rfl

theorem header_effect (pc : s.rip = base+491) (live : s.ms = none)
    (target : canonical (base + 710) = true) :
    let t := execute headerCode s
    t.rip = base + (if actionSize s < 24 then 710 else 509) ∧
    t.regs.rcx = actionSize s - 24 ∧ Kept (initial s) t := by
  have ip : (execute (headerCode.take 2) s).rip + BitVec.ofNat 64 4 + 6 = base + 509 := by
    rw [header_read s live]
    change s.rip + 8 + 4 + 6 = _
    rw [pc]
    simp [BitVec.add_assoc]
  have on : (execute (headerCode.take 2) s).ms = none := by rw [header_read s live]; exact live
  have early : Kept (initial s) (execute (headerCode.take 2) s) := by
    rw [header_read s live]
    exact ⟨live,rfl,rfl,rfl⟩
  have loaded : (execute (headerCode.take 2) s).regs.rcx = actionSize s := by
    rw [header_read s live]
    rfl
  obtain ⟨out,saved,k⟩ := debit _ base 509 24 201 4 ip rfl on target
  rw [loaded] at out saved
  exact ⟨out,saved,early.trans k⟩

theorem fixed_effect (pc : s.rip = base+509) (live : s.ms = none)
    (target : canonical (base + 710) = true) :
    let t := execute fixedCode s
    t.rip = base + (if s.regs.rcx < 32768 then 710 else 522) ∧
    t.regs.rcx = s.regs.rcx - 32768 ∧ Kept s t :=
  debit s base 522 32768 188 7 (by rw [pc]; simp [BitVec.add_assoc]) rfl live target

theorem slots_effect (pc : s.rip = base+522) (live : s.ms = none)
    (target : canonical (base + 710) = true) :
    let t := execute slotsCode s
    t.rip = base + (if s.regs.rcx >>> 14 < eventCount s then 710 else 537) ∧ Kept s t := by
  let u := step shift s
  let v := step ⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 8)),5⟩ u
  obtain ⟨ip,result,k,_⟩ := shift_effect s live
  have c := slot_compare u k.live
  have here : v.rip + 6 = base+537 := by
    unfold v
    rw [c]
    change (step shift s).rip + 5 + 6 = _
    rw [ip,pc]
    simp [BitVec.add_assoc]
  have kept : Kept u v := by
    unfold v
    rw [c]
    exact ⟨k.live,rfl,rfl,rfl⟩
  have flags : Cc.b.eval v.flags = decide (s.regs.rcx >>> 14 < eventCount s) := by
    unfold v
    rw [c]
    change Cc.b.eval (Flags.sub .q u.regs.rcx (eventCount u) u.flags) = _
    rw [below]
    unfold u
    rw [result,k.counter]
  change (let t := step ⟨.jcc .b 173,6⟩ v
          t.rip = _ ∧ Kept s t)
  rw [jump v base 537 173 _ _ here rfl kept.live target flags]
  exact ⟨rfl,k.trans kept |>.trans ⟨kept.live,rfl,rfl,rfl⟩⟩

end Discv5.Step.X86_64
