import Proofs.Discv5RequestMessageARM64Data

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed setupTrace savedBytes saved_length offset_in)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

def initialPrefix (s : State) : Memory := (spilled s).write8 (source s) 136

def prepareTrace (s : State) : List Access :=
  setupTrace s ++
    [plain s.pc 7, plain s.pc 8, plain s.pc 9, plain s.pc 10, plain s.pc 11, writeEvent s.pc 12 (source s) 1,
     plain s.pc 13, readEvent s.pc 14 (request s + 104#64) 8, plain s.pc 15]

structure StoreReady (s t : State) : Prop where
  cursor : Cursor s 16 t
  dst : t.readReg64 .x0 = source s + 1#64
  identifier : t.readReg64 .x1 = requestIdValue s
  size : t.readReg64 .x2 = 8#64
  scratchReg : t.readReg64 (g 28) = scratch s
  requestReg : t.readReg64 (g 19) = request s
  ptr : t.readReg64 (g 20) = source s + 1#64
  contents : t.mem = initialPrefix s

private theorem spill_frame {s : State} (entry : Entry s) : MemFrame s (spilled s) := by
  apply (MemFrame.refl s).writeBytes
  intro i hi
  exact .inl (offset_in (stack_valid entry) (by rw [saved_length] at hi; exact hi))

private theorem pushed_mem (s : State) : (pushed s 6).mem = spilled s := by
  simp only [pushed, State.setMem, State.writeReg64, State.setPC, spilled, stack, Discv5.Bucket.ARM64.stack]

private theorem prepared_stack {s : State} (entry : Entry s) : Cursor s 7 (pushed s 6) := by
  have mem : MemFrame s (pushed s 6).mem := by rw [pushed_mem]; exact spill_frame entry
  refine ⟨rfl, entry.running, mem, rfl, ?_⟩
  have setFrame : CoreFrame s (s.writeReg64 (.gpr 29) (stack s).base) := by
    have h := core_write s 29 (stack s).base s.pc (by decide)
    exact ⟨rfl, h.registers⟩
  exact ⟨rfl, setFrame.registers⟩

private theorem constant_byte {initial s : State} (entry : Entry initial) (cursor : Cursor initial 11 s) :
    let t := writeAt s 9 136 (sitePC initial.pc 12)
    Replay initial.pc (returnPC initial) s [plain initial.pc 11] t ∧ Cursor initial 12 t := by
  apply cursor.write entry 9 136 (by decide)
  · change (program initial.pc).evalInst (.moveWide .W32 .MOVZ (g 9) 136 0) s = _
    have step : (program initial.pc).evalInst (.moveWide .W32 .MOVZ (g 9) 136 0) s =
        writeAt s 9 136 (s.pc + 4#64) := rfl
    rw [step, cursor.pc, site_add _ 11 12 _ rfl]
  · exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

theorem prepare {s : State} (entry : Entry s) : ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ StoreReady s t := by
  have c7 := prepared_stack entry
  obtain ⟨h7, c8⟩ := c7.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  obtain ⟨h8, c9⟩ := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  obtain ⟨h9, c10⟩ := c9.constantAt (j := 10) entry 20 11016 (by decide) (by decide) rfl rfl
  obtain ⟨h10, c11⟩ := c10.addRegsAt (j := 11) entry 20 28 20 (by decide) rfl rfl
  obtain ⟨h11, c12⟩ := constant_byte entry c11
  obtain ⟨h12, c13⟩ := c12.storePrefix entry rfl rfl
  obtain ⟨h13, c14⟩ := c13.moveAt (j := 14) entry 0 20 (by decide) (by decide) rfl rfl
  obtain ⟨h14, c15⟩ := c14.loadWord (j := 15) entry 1 19 (requestLoan s) 104
    (by simp [readRegions]) (show 104 + 8 ≤ 146 from by decide) rfl (by decide) (by decide) rfl rfl
  obtain ⟨h15, c16⟩ := c15.constantAt (j := 16) entry 2 8 (by decide) (by decide) rfl rfl
  let rest := h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append (h14.append h15)))))))
  refine ⟨_, (setup entry).append rest, c16, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have prefix_mem (st : State) (addr : Address) (byte : BitVec 8) (pc : Address) :
      (writePrefix st addr byte pc).mem = st.mem.write8 addr byte := rfl
  have reg_mem (st : State) (r : BitVec 5) (v pc : Address) : (writeAt st r v pc).mem = st.mem := rfl
  simp only [initialPrefix, prefix_mem, reg_mem, pushed_mem]

end Discv5.RequestMessage.ARM64
