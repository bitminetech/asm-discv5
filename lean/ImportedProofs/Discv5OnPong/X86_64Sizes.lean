import ImportedProofs.Discv5OnPong.X86_64SaveArgs
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

theorem four_rule (o : Start l i d code initial)
    (ok : octets i = 4)
    (w : Inv l i d code initial .four s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .four) s (Inv l i d code initial .portField) := by
  obtain ⟨h,clean,selected,seq,req,live,bytes,ptr⟩ := w
  have data := o.before.keep clean
  have widthEq := data.decoded.ip_width live bytes
  have dataEq : (byteView s.mem).read64 ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [← widthEq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : s.mem.readSize .q ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [byteView_read64]
    exact dataEq
  obtain ⟨pathA,curA⟩ := readSizeIP_run o.entry (h.cursor o guard) (show s.regs.r13 + 16#64 = ((ipRoot l i.query)+16#64) by rw [ptr]) raw
  have stepA := travel_readSizeIP initial.rip (BitVec.ofNat 64 (octets i)) s
  have readVal : (readSizeIPState initial.rip (BitVec.ofNat 64 (octets i)) s).regs.r14 = (BitVec.ofNat 64 (octets i)) := rfl
  obtain ⟨path,cursor⟩ := ipv4_run o.entry curA readVal (o.valid _)
  have step := stepA.trans (travel_ipv4 initial.rip (BitVec.ofNat 64 (octets i)) (readSizeIPState initial.rip (BitVec.ofNat 64 (octets i)) s))
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 (octets i)) = 4#64 := by
    rw [ok]
  have pick : ipv4Next (BitVec.ofNat 64 (octets i)) = 42 := by simp [ipv4Next,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    req,
    ⟨bytes,.inl ok⟩,
    ptr,
    readVal⟩

theorem notFour_rule (o : Start l i d code initial)
    (bad : ¬ (octets i = 4))
    (w : Inv l i d code initial .four s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .four) s (Inv l i d code initial .sixteen) := by
  obtain ⟨h,clean,selected,seq,req,live,bytes,ptr⟩ := w
  have data := o.before.keep clean
  have widthEq := data.decoded.ip_width live bytes
  have dataEq : (byteView s.mem).read64 ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [← widthEq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : s.mem.readSize .q ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [byteView_read64]
    exact dataEq
  obtain ⟨pathA,curA⟩ := readSizeIP_run o.entry (h.cursor o guard) (show s.regs.r13 + 16#64 = ((ipRoot l i.query)+16#64) by rw [ptr]) raw
  have stepA := travel_readSizeIP initial.rip (BitVec.ofNat 64 (octets i)) s
  have readVal : (readSizeIPState initial.rip (BitVec.ofNat 64 (octets i)) s).regs.r14 = (BitVec.ofNat 64 (octets i)) := rfl
  obtain ⟨path,cursor⟩ := ipv4_run o.entry curA readVal (o.valid _)
  have step := stepA.trans (travel_ipv4 initial.rip (BitVec.ofNat 64 (octets i)) (readSizeIPState initial.rip (BitVec.ofNat 64 (octets i)) s))
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 (octets i)) ≠ 4#64 := by
    intro h
    apply bad
    exact widthEq.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : ipv4Next (BitVec.ofNat 64 (octets i)) = 40 := by simp [ipv4Next,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    req,
    live,
    bytes,
    ptr,
    readVal,
    bad⟩

theorem sixteen_rule (o : Start l i d code initial)
    (ok : octets i = 16)
    (w : Inv l i d code initial .sixteen s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .sixteen) s (Inv l i d code initial .portField) := by
  obtain ⟨h,clean,selected,seq,req,live,bytes,ptr,size,notFour⟩ := w
  have data := o.before.keep clean
  have widthEq := data.decoded.ip_width live bytes
  have dataEq : (byteView s.mem).read64 ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [← widthEq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  obtain ⟨path,cursor⟩ := ipv6_run o.entry (h.cursor o guard) size (o.valid _)
  have step := travel_ipv6 initial.rip (BitVec.ofNat 64 (octets i)) s
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 (octets i)) = 16#64 := by
    rw [ok]
  have pick : ipv6Next (BitVec.ofNat 64 (octets i)) = 42 := by simp [ipv6Next,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data]; exact clean,
    selected,
    seq,
    req,
    ⟨bytes,.inr ok⟩,
    ptr,
    size⟩

theorem wrongWidth_rule (o : Start l i d code initial)
    (bad : ¬ (octets i = 16))
    (w : Inv l i d code initial .sixteen s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .sixteen) s (Inv l i d code initial .retire) := by
  obtain ⟨h,clean,selected,seq,req,live,bytes,ptr,size,notFour⟩ := w
  have data := o.before.keep clean
  have widthEq := data.decoded.ip_width live bytes
  have dataEq : (byteView s.mem).read64 ((ipRoot l i.query)+16#64) = (BitVec.ofNat 64 (octets i)) := by
    rw [← widthEq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  obtain ⟨path,cursor⟩ := ipv6_run o.entry (h.cursor o guard) size (o.valid _)
  have step := travel_ipv6 initial.rip (BitVec.ofNat 64 (octets i)) s
  have pins := step.pins h cursor.pc
  have branch : (BitVec.ofNat 64 (octets i)) ≠ 16#64 := by
    intro h
    apply bad
    exact widthEq.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : ipv6Next (BitVec.ofNat 64 (octets i)) = 76 := by simp [ipv6Next,branch]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  have v4 : width (byteView s.mem) (ipRoot l i.query) ≠ 4#64 :=
    fun e => notFour (widthEq.symm.trans (congrArg BitVec.toNat e))
  have miss := data.decoded.bad_width live ((data.decoded.ip_kind live).mpr bytes) v4
    (fun e => bad (widthEq.symm.trans (congrArg BitVec.toNat e)))
  exact ⟨pins,selected,
    seq,
    req,
    skipped_ip miss (by rw [step.data]; exact clean)⟩

end Discv5.OnPong.X86_64
