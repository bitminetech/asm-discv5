import Proofs.Discv5RequestMessageX86_64Store

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in read_word_unchanged)

set_option maxRecDepth 14000
set_option linter.unusedSimpArgs false

def prefixEnd (s : Cpu) : Address := source s + 9#64

def dispatchTrace (s : Cpu) : List Access :=
  [event s.rip 15, readEvent s.rip 16 (request s + 125#64) 1, event s.rip 17]

def compareType (s : Cpu) (addr pc : Address) : Cpu :=
  {s with flags := Flags.sub .b (s.mem.readSize .b addr) 1 s.flags, rip := pc}

private theorem byte_read (m : Mem) (p : Address) :
    m.readSize .b p = (m.read p).setWidth 64 := by
  change ((0#64 <<< 8) ||| (m.read p).setWidth 64) = _
  simp

private theorem byte_one (value : BitVec 8) :
    ((value.setWidth 64 - 1#64) &&& 255#64 &&& 255#64 == 0#64) = (value == 1#8) := by
  decide +revert +kernel

theorem Cursor.compareRequestType {a : Authority} {s u : Cpu} (entry : Entry a s)
    (cursor : Cursor s 16 u) (base : u.regs.rbx = request s) :
    let t := compareType u (request s + 125#64) (sitePC s.rip 17)
    Replay s.rip (continuation s) u [readEvent s.rip 16 (request s + 125#64) 1] t ∧
      Cursor s 17 t ∧ t.flags.zf = (requestType s == 1#8) := by
  dsimp only
  have address (next : Address) : (relative .rbx 125).addr u next = request s + 125#64 := by
    simp [Ea.addr, Ea.offset, relative, MsgFinish.X86_64.relative, Regs.get, base]
  refine ⟨?_, ⟨rfl, cursor.live, cursor.frame, cursor.stable⟩, ?_⟩
  · apply cursor.instruction entry
    · change step ⟨.bin .cmp .b (.mem (relative .rbx 125)) (.imm 1), 4⟩ u = _
      rw [step_cmp_mem_imm .b _ 1 cursor.live rfl, address, cursor.pc, site_add _ 16 17 4#64 rfl]
      rfl
    · change (⟨u.rip, 4, some ((relative .rbx 125).addr u (u.rip + 4#64), 1), none⟩ : Access) = _
      rw [address, cursor.pc]
      rfl
  · have stable : u.mem.read (request s + 125#64) = requestType s :=
      cursor.frame.outside _ (stable_outside entry (r := requestLoan s) (by simp [readRegions])
        (offset_in (entry.inputsValid _ (by simp [readRegions])) (show 125 < 146 by decide)))
    unfold compareType
    rw [byte_read, stable]
    exact byte_one _

structure Dispatch (s t : Cpu) (i : Site) : Prop where
  cursor : Cursor s i t
  sp : t.regs.rsp = spillAddress s 7
  scratchReg : t.regs.r15 = scratch s
  requestReg : t.regs.rbx = request s
  tempReg : t.regs.rbp = prefixEnd s
  memory : t.mem =
    StoreBE.X86_64.writeBytes ((initialized s).writeSize .q (spillAddress s 8) (sitePC s.rip 15))
      (source s + 1#64) (idBytes s)

theorem dispatch {a : Authority} {s u : Cpu} (entry : Entry a s) (stored : StoreDone s u) :
    ∃ t, Replay s.rip (continuation s) u (dispatchTrace s) t ∧
      (if requestType s = 1#8 then Dispatch s t 18 else Dispatch s t 25) := by
  obtain ⟨move, c16⟩ := stored.cursor.arithmeticAt (j := 16) entry .add (.inl rfl) .rbp 9 4 rfl rfl
  let v := arithmetic u .add .rbp 9 (sitePC s.rip 16)
  have c16' : Cursor s 16 v := c16
  have requestReg : v.regs.rbx = request s := stored.requestReg
  obtain ⟨cmp, c17, z⟩ := c16'.compareRequestType entry requestReg
  let w := compareType v (request s + 125#64) (sitePC s.rip 17)
  have c17' : Cursor s 17 w := c17
  have flags : w.flags.zf = (requestType s == 1#8) := z
  have ready (j : Site) (position : Cursor s j (w.setRip (sitePC s.rip j))) :
      Dispatch s (w.setRip (sitePC s.rip j)) j := by
    refine ⟨position, stored.sp, stored.scratchReg, stored.requestReg, ?_, stored.contents⟩
    change u.regs.rbp + 9#64 = prefixEnd s
    rw [stored.fromTemp, prefixEnd]
  by_cases ping : requestType s = 1#8
  · have branch : Cc.ne.eval w.flags = false := by
      change Bool.not w.flags.zf = false
      rw [flags, ping]
      rfl
    obtain ⟨jump, endpoint⟩ := c17'.branchAt (j := 18) entry .ne 26 false rfl branch rfl
    refine ⟨_, move.append (cmp.append jump), ?_⟩
    rw [if_pos ping]
    exact ready 18 endpoint
  · have branch : Cc.ne.eval w.flags = true := by
      change Bool.not w.flags.zf = true
      simp [flags, ping]
    obtain ⟨jump, endpoint⟩ := c17'.branchAt (j := 25) entry .ne 26 true rfl branch rfl
    refine ⟨_, move.append (cmp.append jump), ?_⟩
    rw [if_neg ping]
    exact ready 25 endpoint

end Discv5.RequestMessage.X86_64
