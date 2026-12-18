import ImportedProofs.Discv5HandleMessage.X86_64IdCopy

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 225000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode.X86_64 (fixedRegs)
open OnPong.X86_64 (Returned)
variable {t u : Cpu} {base : Address} {q v w : Address}

structure Carried (s t : Cpu) : Prop where
  work : t.regs.r15 = s.regs.r15
  label : t.regs.r13 = s.regs.r13
  sp : t.regs.rsp = s.regs.rsp
  fixed : fixedRegs t = fixedRegs s

theorem Carried.trans (h : Carried s t) (k : Carried t u) : Carried s u :=
  ⟨k.work.trans h.work,k.label.trans h.label,k.sp.trans h.sp,k.fixed.trans h.fixed⟩

theorem Carried.tagged (h : Carried s t) (a : Tagged l tag s) : Tagged l tag t :=
  ⟨h.work.trans a.work,h.label.trans a.label⟩

private theorem root_regs (s : Cpu) (pc1 pc2 val : Address) :
    Carried s (addRegister (movePC s .rax val pc1) .rax 24 pc2) :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem scalar_regs (s : Cpu) (base kind : Address) :
    Carried s (scalarRootState base kind s) := ⟨rfl,rfl,rfl,rfl⟩

private theorem root_result (s : Cpu) (base kind : Address) :
    Carried s (rootState base kind s) := by
  have h := root_regs s (sitePC base 30) (sitePC base 31) (s.regs.r15+23776)
  exact h.trans (scalar_regs _ base kind)

private theorem prep_src (s : Cpu) (v pc : Address) :
    Carried s (movePC s .rdi v pc) := ⟨rfl,rfl,rfl,rfl⟩

private theorem prep_dst (s : Cpu) (v pc : Address) :
    Carried s (movePC s .rsi v pc) := ⟨rfl,rfl,rfl,rfl⟩

private theorem prep_capacity (s : Cpu) (pc addr : Address) :
    Carried s (putWord s pc addr 40984) := ⟨rfl,rfl,rfl,rfl⟩

theorem root_carried
    (state : t = (decodeFailedState base v s) ∨ t = rootState base 1#64 (decodeFailedState base v s) ∨
      t = rootState base 2#64 (decodeFailedState base v s)) : Carried s t := by
  have h : Carried s (decodeFailedState base v s) := ⟨rfl,rfl,rfl,rfl⟩
  rcases state with rfl | rfl | rfl
  · exact h
  · exact h.trans (root_result _ _ _)
  · exact h.trans (root_result _ _ _)

theorem field_carried
    (state : t = missingIdState base q s ∨ t = kindState base q 2#64 s ∨
      t = checkSizeState base w (kindState base q 1#64 s)) : Carried s t := by
  rcases state with rfl | rfl | rfl <;>
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem after_call {dest back : Address}
    (ret : Returned ((s.push .q back).setRip dest) t) :
    t.rip = back ∧ t.ms = none ∧ Carried s t := by
  have loc : continuation ((s.push .q back).setRip dest) = back :=
    Bucket.X86_64.read_write_word s.mem (s.regs.rsp-8#64) _
  obtain ⟨_,_,_,label,_,work⟩ := ret.saved
  exact ⟨ret.pc.trans loc,ret.running,work,label,ret.sp.trans (BitVec.sub_add_cancel _ _),ret.fixed⟩

theorem lookup_carried (ret : Returned (lookupState base s) t) : Carried s t := by
  have prep : Carried s (fieldArgsState base s) := by
    exact ⟨rfl,rfl,rfl,rfl⟩
  exact prep.trans (after_call (s := fieldArgsState base s) ret).2.2

theorem decoder_carried {dest : Address}
    (ret : Returned (decodeCall base dest (enterState base l s)) t) :
    t.rip = sitePC base 27 ∧ t.ms = none ∧ Carried s t := by
  have prep : Carried s (enterState base l s) :=
    ((prep_dst s _ _).trans (prep_capacity _ _ _)).trans (prep_src _ _ _)
  obtain ⟨pc,live,post⟩ := after_call (s := enterState base l s) ret
  exact ⟨pc,live,prep.trans post⟩

end Discv5.HandleMessage.X86_64
