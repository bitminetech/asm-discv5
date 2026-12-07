import Proofs.Discv5ShellEndpointX86_64Transfer

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (offset_in)
open Discv5.ShellSockaddr.X86_64 (memory sitePC site_add putReg putMem shift_span readN_from branch)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5500

def setFlagsAt (s : Cpu) (flags : Flags) (pc : Address) : Cpu :=
  { s with flags := flags, rip := pc }

theorem read_input {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cursor : Cursor profile s off t) (loc : Nat) (sz : Size)
    (fit : loc + sz.bytes ≤ 24) :
    t.mem.readSize sz (input s + BitVec.ofNat 64 loc) = s.mem.readSize sz (input s + BitVec.ofNat 64 loc) := by
  unfold Mem.readSize
  apply readN_from
  intro i within
  exact unchanged_between cursor.frame entry.inputApart _ (shift_span entry.inputValid fit i within)

theorem load_zero {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (size : Size) (loc len : Nat)
    (pointer : t.regs.rdi = input s) (fit : loc + size.bytes ≤ 24)
    (hit : At profile off ⟨.movx .zero .d size .rcx (memory .rdi (BitVec.ofNat 64 loc)), len⟩) :
    let v := s.mem.readSize size (input s + BitVec.ofNat 64 loc)
    let after := putReg t .rcx (Value.trunc .d (Value.zext size v)) (sitePC s.rip (off+len))
    Cursor profile s (off+len) after ∧
      Segment profile s.rip (continuation s) t [reading s off len loc size.bytes] after := by
  dsimp only
  let ea : Ea := {base := some .rdi, disp := BitVec.ofNat 64 loc}
  have ptr : ea.addr t (t.rip + BitVec.ofNat 64 len) = input s + BitVec.ofNat 64 loc := by
    simp [ea, Ea.addr, Ea.offset, show t.regs.get .rdi = input s from pointer]
  have advance : t.rip + BitVec.ofNat 64 len = sitePC s.rip (off+len) := by rw [cur.pc, site_add]
  have stepValue : step ⟨.movx .zero .d size .rcx (memory .rdi (BitVec.ofNat 64 loc)), len⟩ t =
      putReg t .rcx (Value.trunc .d (Value.zext size (s.mem.readSize size (input s + BitVec.ofNat 64 loc))))
        (sitePC s.rip (off+len)) := by
    change step ⟨.movx .zero .d size .rcx (.mem ea), len⟩ t = _
    rw [step_movx_memsrc .zero .d size .rcx ea cur.live rfl, ptr, Cpu.readMem, read_input entry cur loc size fit, advance]
    rfl
  have event : observe t ⟨.movx .zero .d size .rcx (memory .rdi (BitVec.ofNat 64 loc)), len⟩ =
      reading s off len loc size.bytes := by
    change (⟨t.rip, len, some (ea.addr t (t.rip + BitVec.ofNat 64 len), size.bytes), none⟩ : Access) = _
    rw [ptr, cur.pc]
    rfl
  exact ⟨⟨rfl, cur.live, cur.frame⟩, at_step entry cur hit stepValue event⟩

theorem compare_family {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (v : Address)
    (hit : At profile off (compareFamily v)) :
    let after := setFlagsAt t (Flags.sub .d (t.getReg .d .rcx) (Value.trunc .d v) t.flags) (sitePC s.rip (off+3))
    Cursor profile s (off+3) after ∧ Segment profile s.rip (continuation s) t [plain s off 3] after := by
  dsimp only
  have sem : step (compareFamily v) t =
      setFlagsAt t (Flags.sub .d (t.getReg .d .rcx) (Value.trunc .d v) t.flags) (sitePC s.rip (off+3)) := by
    rw [compareFamily, step_cmp_reg_imm _ _ _ cur.live, cur.pc, site_add]
    rfl
  exact ⟨⟨rfl,cur.live,cur.frame⟩, at_step entry cur hit sem
    (congrArg (fun pc => (⟨pc,3,none,none⟩ : Access)) cur.pc)⟩

theorem jump {profile : Profile} {g : Grants} {s t : Cpu} {off target : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (ahead : off+2 ≤ target)
    (fit : target < (image profile).length)
    (hit : At profile off ⟨.jmp (.rel (BitVec.ofNat 64 (target-(off+2)))), 2⟩) :
    let after := t.setRip (sitePC s.rip target)
    Cursor profile s target after ∧ Segment profile s.rip (continuation s) t [plain s off 2] after := by
  dsimp only
  have addr : t.rip + BitVec.ofNat 64 2 + BitVec.ofNat 64 (target-(off+2)) = sitePC s.rip target := by
    rw [cur.pc, site_add, site_add, show off+2+(target-(off+2)) = target by omega]
  have permitted : canonical (sitePC s.rip target) = true := (entry.codeGrant _ (offset_in entry.codeValid fit)).2
  have exact : step ⟨.jmp (.rel (BitVec.ofNat 64 (target-(off+2)))), 2⟩ t = t.setRip (sitePC s.rip target) := by
    simp [step, Cpu.stopped, cur.live, Cpu.setRipChecked, Cpu.setRip, addr, permitted]
  exact ⟨⟨rfl,cur.live,cur.frame⟩, at_step entry cur hit exact
    (congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cur.pc)⟩

theorem branch_ne {profile : Profile} {g : Grants} {s t : Cpu} {off target : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (ahead : off+2 ≤ target)
    (fit : target < (image profile).length) (flag : Bool)
    (hit : At profile off (branch (BitVec.ofNat 64 (target-(off+2)))))
    (taken : (!t.flags.zf : Bool) = flag) :
    let dest := if flag then target else off+2
    let after := t.setRip (sitePC s.rip dest)
    Cursor profile s dest after ∧ Segment profile s.rip (continuation s) t [plain s off 2] after := by
  dsimp only
  have addr : t.rip + BitVec.ofNat 64 2 + BitVec.ofNat 64 (target-(off+2)) = sitePC s.rip target := by
    rw [cur.pc, site_add, site_add, show off+2+(target-(off+2)) = target by omega]
  have permitted : canonical (sitePC s.rip target) = true := (entry.codeGrant _ (offset_in entry.codeValid fit)).2
  have next : t.rip + BitVec.ofNat 64 2 = sitePC s.rip (off+2) := by rw [cur.pc, site_add]
  have sem : step (branch (BitVec.ofNat 64 (target-(off+2)))) t =
      t.setRip (sitePC s.rip (if flag then target else off+2)) := by
    rw [branch, step_jcc .ne _ cur.live (fun _ => addr.symm ▸ permitted)]
    change { t with rip := if (!t.flags.zf : Bool) then _ else _ } = _
    rw [taken, addr, next]
    cases flag <;> rfl
  exact ⟨⟨rfl,cur.live,cur.frame⟩, at_step entry cur hit sem
    (congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cur.pc)⟩

end Discv5.ShellEndpoint.X86_64
