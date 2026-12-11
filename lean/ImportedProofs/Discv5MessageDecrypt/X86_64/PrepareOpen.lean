import ImportedProofs.Discv5MessageDecrypt.X86_64.StageFrame

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference Crypto.X86_64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

structure OpenPrepared (original child : Cpu) (base target : Val) (packet : ByteList)
    (header : Header) : Prop where
  pc : child.rip = target
  stack : child.regs.get .rsp = (childReturn original).base
  live : child.ms = none
  direction : child.flags.df = false
  link : child.mem.readSize .q (child.regs.get .rsp) = base + 132#64
  keyArg : child.regs.rdi = original.regs.rsi
  nonceArg : child.regs.rsi = original.regs.rdi + 16#64
  sealedArg : child.regs.rdx = privateStack original
  aadArg : child.regs.rcx = original.regs.rdi + 528#64
  outputArg : child.regs.r8 = original.regs.rcx
  frame : ∀ p, ¬(staging original).Contains p → child.mem.read p = (pushSaves original).read p
  encoded : EncodedByteList (byteView child.mem) (privateStack original) (sealedList packet.bytes header)

private theorem keep_encoding {m n : Mem} {sp : Val} {payload : ByteList}
    (encoded : EncodedByteList (byteView m) sp payload)
    (layout : payload.WellFormed) (size : payload.size ≤ 1304)
    (valid : (⟨sp, 1304⟩ : Region).Valid)
    (stays : ∀ i < 1304, n.read (sp + BitVec.ofNat 64 i) = m.read (sp + BitVec.ofNat 64 i)) :
    EncodedByteList (byteView n) sp payload := by
  apply encoded.preserved layout size valid
  intro p inside
  obtain ⟨i, hi, address⟩ := offset_of_contains inside
  have same : n.read p = m.read p := address ▸ stays i hi
  change some (none, n.read p) = some (none, m.read p)
  exact congrArg (fun b => some (none, b)) same

theorem prepare_gcm_call {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s guarded child : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity)
    {before : List Event} (prefixRun : LinkedReplay (wrapperFamily base wc wg) a s before child)
    (guard : AfterGuard s guarded base packet header)
    (staged : CopyPrepared s child base copy packet header)
    (actual : child = enterChild (executeLinear prepareCopy guarded) copy) :
    ∃ events entered, LinkedReplay (fullFamily base copy gcm wc wg) a child events entered ∧
      OpenPrepared s entered base gcm packet header ∧
      ∃ copyEvents finish observations,
        Discv5.Copy.X86_64.Completed child finish observations ∧
        copyEvents.map (fun e : Event => (e.1, e.2.1.len, e.2.2)) =
          observations.map (fun obs => (obs.fetch, obs.width, copyObservationData obs)) ∧
        copyEvents.length = (sealed packet.bytes header).size + 4 ∧
        events = copyEvents ++ (prepareOpenTrace (base + 107#64) ++
          [(base + 127#64, callInstruction wg, [⟨true, privateStack s - 8#64, 8⟩])]) := by
  obtain ⟨entry, canon⟩ := derive_copy_entry h prefixRun staged
  have codeRights := h.copyRights
  rw [← staged.pc] at codeRights
  obtain ⟨finish, copyEvents, observations, runCopy, completed, live, copyTrace, copied, _, kept, sp, frame⟩ :=
    checked_copy entry canon codeRights
  have stack : finish.regs.get .rsp = privateStack s := by
    change finish.regs.rsp = _
    rw [sp, show child.regs.rsp = (childReturn s).base from staged.sp, child_return_address]
    bv_omega
  have rbx := congrArg (fun x : Cpu => x.regs.get .rbx) kept
  have rbp := congrArg (fun x : Cpu => x.regs.get .rbp) kept
  have r13 := congrArg (fun x : Cpu => x.regs.get .r13) kept
  have direction : finish.flags.df = false := (congrArg (fun x : Cpu => x.flags.df) kept).trans staged.direction
  have pc := completed.2.trans staged.link
  obtain ⟨readyEvents, preparation⟩ := open_preparation_path h.codeRights pc live
  have copiedCode := runCopy.keeps_code h.codeRights (prefixRun.keeps_code h.codeRights (wrapper_loaded h.nativeLoaded))
  have ready := preparation.replay h.codeRights copiedCode
  have loaded := ready.keeps_code h.codeRights copiedCode
  let prep := executeLinear prepareOpen finish
  obtain ⟨prepPC, prepLive, df, rsp, memory, keyp, nonce, sealedp, aad, out⟩ := open_arguments finish live
  have atCall : prep.rip = base + 127#64 := by
    rw [prepPC, pc, BitVec.add_assoc]
    rfl
  have target : canonical gcm = true := by
    let im := Crypto.AES128GCMAD.X86_64.Image.wrapper
    have right : CodeAuthority im.bytes gcm a := h.gcmRights im
    have nonempty : 0 < byteLength im.bytes := by decide +kernel
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (right.code 0 nonempty).1
  have call := native_child_call h.codeRights loaded (linked_open_site wc wg) (by decide)
    atCall prepLive target (gcm_call_delta h.relocation)
    (call_return_slot_grants h.stackAccess (rsp.trans stack))
  rw [staged.pc] at runCopy
  have beforeGCM := (lift_copy (gcmBase := gcm) (base := base) (copy := wc) (gcm := wg) runCopy).append
    (lift_wrapper_and_open (lift_wrapper (child := gcm) (ready.append call)))
  refine ⟨_, _, beforeGCM, ⟨rfl, ?_, prepLive, df.trans direction, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change prep.regs.get .rsp - 8#64 = _
    rw [rsp, stack, child_return_address]
  · change (prep.mem.writeSize .q (prep.regs.get .rsp - 8#64) (prep.rip + 5#64)).readSize .q
      (prep.regs.get .rsp - 8#64) = _
    rw [read64_write64, atCall, BitVec.add_assoc]
    rfl
  · exact keyp.trans (rbp.trans staged.keyArg)
  · exact nonce.trans (congrArg (· + 16#64) (rbx.trans staged.headerArg))
  · exact sealedp.trans stack
  · exact aad.trans (congrArg (· + 528#64) (rbx.trans staged.headerArg))
  · exact out.trans (r13.trans staged.messageArg)
  · intro p outside
    have safeCopy : ¬(Discv5.Copy.X86_64.destination child).Contains p := by
      intro hit
      apply outside (copy_dest_in_staging h.stackAccess.valid h.matching (packet := packet) (header := header) ?_)
      change child.regs.rdi.toNat ≤ p.toNat ∧ p.toNat < child.regs.rdi.toNat + child.regs.rdx.toNat at hit
      rw [staged.destination, staged.size] at hit
      exact hit
    obtain ⟨_, _, _, copySP, copyMem, _⟩ := copy_arguments guarded guard.live
    have beforeCopy := child_call_staging h.stackAccess.valid (copySP.trans guard.stack) (dest := copy) outside
    change (enterChild prep gcm).mem.read p = _
    calc
      _ = prep.mem.read p := child_call_staging h.stackAccess.valid (rsp.trans stack) outside
      _ = finish.mem.read p := congrArg (·.read p) memory
      _ = child.mem.read p := frame p safeCopy
      _ = (executeLinear prepareCopy guarded).mem.read p := actual.symm ▸ beforeCopy
      _ = (sealedHeader guarded).read p := congrArg (·.read p) copyMem
      _ = guarded.mem.read p := sealed_header_staging h.stackAccess.valid guard.stack outside
      _ = (pushSaves s).read p := congrArg (·.read p) guard.mem
  · have initial := encoded_copy h prefixRun guard staged actual copied frame
    have stays (i : Nat) (inside : i < 1304) :
        (prep.mem.writeSize .q (prep.regs.get .rsp - 8#64) (prep.rip + 5#64)).read
          (privateStack s + BitVec.ofNat 64 i) = finish.mem.read (privateStack s + BitVec.ofNat 64 i) := by
      rw [memory, rsp, stack]
      apply MemoryEffect.frame (.write .q (privateStack s - 8#64) _)
      intro overlap
      obtain ⟨j, small, eq⟩ := overlap
      change j < 8 at small
      have boundI : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have boundJ : (BitVec.ofNat 64 j).toNat = j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      bv_omega
    have valid : (⟨privateStack s, 1304⟩ : Region).Valid := by
      rw [private_stack_offset]
      exact (read_slice h.stackAccess.toReadRegion 1544 1304 (show 2848 ≤ 2912 by decide)).valid
    exact keep_encoding initial h.matching.layouts.2 (Nat.le_refl _) valid stays
  · refine ⟨copyEvents, finish, observations, completed, copyTrace, ?_, ?_⟩
    · have counts := congrArg List.length copyTrace
      simp only [List.length_map] at counts
      have len := ((_root_.X86_64.discv5_copy.equal.termination _ _ entry).2.1 _ _ completed).2
      exact counts.trans (len.trans (congrArg (· + 4) staged.size))
    · rw [preparation.trace, prepare_open_trace finish live, pc, atCall,
        show prep.regs.rsp = privateStack s from rsp.trans stack]

end Discv5.MessageDecrypt.X86_64
