import Proofs.Discv5MsgFinishARM64Store

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
open Discv5.Bucket.ARM64 (pushed setupTrace savedBytes saved_length offset_in)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def plain (base : Address) (i : Site) : Access := ⟨sitePC base i, none, none⟩

def typeAddress (s : State) : Address := destination s + 24#64
def headerAddress (s : State) : Address := typeAddress s + 1#64

def initialized (s : State) : Memory :=
  ((((spilled s).write64 (destination s + 16#64) 0).write64 (destination s) 1304).write64
    (destination s + 8#64) 24).write8 (typeAddress s) ((kind s).truncate 8)

def prepareTrace (s : State) : List Access :=
  setupTrace s ++ [plain s.pc 7, plain s.pc 8, plain s.pc 9, plain s.pc 10, plain s.pc 11,
    plain s.pc 12, plain s.pc 13, ⟨sitePC s.pc 14, none, some (destination s + 16#64, 8)⟩,
    plain s.pc 15, ⟨sitePC s.pc 16, none, some (destination s + 0#64, 8)⟩,
    plain s.pc 17, ⟨sitePC s.pc 18, none, some (destination s + 8#64, 8)⟩,
    plain s.pc 19, ⟨sitePC s.pc 20, none, some (typeAddress s, 1)⟩, plain s.pc 21, plain s.pc 22]

structure HeaderReady (initial current : State) : Prop where
  cursor : Cursor initial 23 current
  out : current.readReg64 .x0 = headerAddress initial
  len : current.readReg64 .x1 = length initial
  tag : current.readReg64 .x2 = 0xc0#64
  scratchReg : current.readReg64 (.gpr 28) = scratch initial
  messageReg : current.readReg64 (.gpr 21) = destination initial
  lengthReg : current.readReg64 (.gpr 20) = length initial
  memory : current.mem = initialized initial

private theorem spill_frame {s : State} (entry : Entry s) : MemFrame s (spilled s) := by
  apply (MemFrame.refl s).writeBytes
  intro i h
  left
  rw [saved_length] at h
  exact offset_in (stack_valid entry) h

private theorem before_setup {s : State} (entry : Entry s) : Cursor s 7 (pushed s 6) := by
  have pc : (pushed s 6).pc = sitePC s.pc 7 := rfl
  have live : (pushed s 6).status = .Running := by
    change s.status = .Running
    exact entry.running
  have mem : (pushed s 6).mem = spilled s := by
    simp only [pushed, State.setMem, State.writeReg64, State.setPC, spilled, stack, Discv5.Bucket.ARM64.stack]
  have sp : (pushed s 6).sp = (stack s).base := rfl
  have frame : MemFrame s (pushed s 6).mem := mem.symm ▸ spill_frame entry
  refine ⟨pc, live, frame, sp, ?_⟩
  refine ⟨rfl, ?_⟩
  intro r keep
  have avoid (h : r = 29#5) : False := by subst r; contradiction
  by_cases zr : r = 31#5
  · subst r
    rfl
  · have neqZero : (r == 31#5) = false := beq_eq_false_iff_ne.mpr zr
    simp only [pushed, State.readReg64, State.setPC, State.setMem, State.writeReg64,
      RegFile.read, RegFile.write, neqZero, Bool.false_eq_true, if_false]
    simp
    intro h
    exact (avoid h).elim

private theorem writeAt_mem (s : State) (r : BitVec 5) (v next : Address) :
    (writeAt s r v next).mem = s.mem := rfl

private theorem writeWord_mem (s : State) (p v next : Address) :
    (writeWord s p v next).mem = s.mem.write64 p v := rfl

private theorem writeKind_mem (s : State) (p v next : Address) :
    (writeKind s p v next).mem = s.mem.write8 p (v.truncate 8) := rfl

private theorem pushed_mem (s : State) : (pushed s 6).mem = spilled s := by
  simp only [pushed, State.setMem, State.writeReg64, State.setPC, spilled, stack, Discv5.Bucket.ARM64.stack]

theorem prepare {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ HeaderReady s t := by
  have c7 := before_setup entry
  obtain ⟨h7, c8⟩ := c7.moveAt (j := 8) entry 28 0 (by decide) (by decide) rfl rfl
  obtain ⟨h8, c9⟩ := c8.moveAt (j := 9) entry 19 1 (by decide) (by decide) rfl rfl
  obtain ⟨h9, c10⟩ := c9.constantAt (j := 10) entry 9 11016 (by decide) (by decide) rfl rfl
  obtain ⟨h10, c11⟩ := c10.addRegsAt (j := 11) entry 9 28 9 (by decide) rfl rfl
  obtain ⟨h11, c12⟩ := c11.subRegsAt (j := 12) entry 20 2 9 (by decide) rfl rfl
  obtain ⟨h12, c13⟩ := c12.constantAt (j := 13) entry 21 5472 (by decide) (by decide) rfl rfl
  obtain ⟨h13, c14⟩ := c13.addRegsAt (j := 14) entry 21 28 21 (by decide) rfl rfl
  have min : 25 ≤ (output s).size := by change 25 ≤ 24 + 1 + _ + _; omega
  obtain ⟨h14, c15⟩ := c14.storeWordAt (j := 15) entry .xzr 21 16 (by omega) rfl rfl rfl
  obtain ⟨h15, c16⟩ := c15.constantAt (j := 16) entry 17 1304 (by decide) (by decide) rfl rfl
  obtain ⟨h16, c17⟩ := c16.storeWordAt (j := 17) entry (.gpr 17) 21 0 (by omega) rfl rfl rfl
  obtain ⟨h17, c18⟩ := c17.constantAt (j := 18) entry 17 24 (by decide) (by decide) rfl rfl
  obtain ⟨h18, c19⟩ := c18.storeWordAt (j := 19) entry (.gpr 17) 21 8 (by omega) rfl rfl rfl
  obtain ⟨h19, c20⟩ := c19.addAt (j := 20) entry 0 21 24 (by decide) (by decide) rfl rfl
  obtain ⟨h20, c21⟩ := c20.storeKindAt entry rfl
  obtain ⟨h21, c22⟩ := c21.moveAt (j := 22) entry 1 20 (by decide) (by decide) rfl rfl
  obtain ⟨h22, c23⟩ := c22.constantAt (j := 23) entry 2 192 (by decide) (by decide) rfl rfl
  let rest := h7.append (h8.append (h9.append (h10.append (h11.append (h12.append (h13.append
    (h14.append (h15.append (h16.append (h17.append (h18.append (h19.append (h20.append (h21.append h22))))))))))))))
  refine ⟨_, (setup entry).append rest, c23, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [writeAt_mem, writeWord_mem, writeKind_mem, pushed_mem, BitVec.add_zero, initialized]
  rfl

end Discv5.MsgFinish.ARM64
