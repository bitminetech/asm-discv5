import Proofs.Discv5ShellReceiveX86_64LinuxConfirm
import Proofs.Discv5ShellReceiveX86_64LinuxRecv
import Proofs.Discv5ShellReceiveX86_64LinuxLocal

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem poll_frame {g table socket deadline s u} (e : Entry g table socket deadline s)
    (placed : u.regs.rdi = s.regs.rsp - 216 + 136)
    (timeout : u.regs.rdx = 0 ∨ u.regs.rdx = s.regs.rsp - 216 + 144)
    (completion : PollCompletion) : LocalFrame s u.mem (completion.write u) := by
  let m := completion.revents.elim u.mem fun bits => u.mem.writeSize .w (u.regs.rdi+6) (bits.zeroExtend 64)
  have base : LocalFrame s u.mem m := by
    cases h : completion.revents with
    | none => simp [m, h, LocalFrame]
    | some bits =>
      simp only [m, h, Option.elim_some]
      apply local_write
      intro i hi
      apply Or.inl
      change i < 2 at hi
      rw [placed, BitVec.add_assoc (s.regs.rsp-216) 136 6,
        show (136 : Val) + 6 = BitVec.ofNat 64 142 from rfl]
      exact (show (scratch s).Contains (s.regs.rsp - 216 + BitVec.ofNat 64 142 + BitVec.ofNat 64 i) from
        scratch_span e (width := 216) (off := 142) (by decide) (by omega) (by omega))
  change LocalFrame s u.mem (if u.regs.rdx = 0 then m else
    completion.residual.elim m fun (sec, nano) =>
      (m.writeSize .q u.regs.rdx sec).writeSize .q (u.regs.rdx + 8) nano)
  by_cases infinite : u.regs.rdx = 0
  · simpa [infinite] using base
  · rw [if_neg infinite, timeout.resolve_left infinite]
    cases left : completion.residual with
    | none => simpa [left] using base
    | some r =>
      simp only [Option.elim_some]
      have a : LocalFrame s m (m.writeSize .q (s.regs.rsp - 216 + 144) r.1) := by
        apply local_write
        intro i hi
        apply Or.inl
        exact scratch_span e (width := 216) (off := 144) (by decide)
          (by change i < 8 at hi; omega) (by change i < 8 at hi; omega)
      apply (base.trans a).trans
      apply local_write
      intro i hi
      apply Or.inl
      rw [BitVec.add_assoc (s.regs.rsp-216) 144 8,
        show (144 : Val) + 8 = BitVec.ofNat 64 152 from rfl]
      exact scratch_span e (width := 216) (off := 152) (by decide)
        (by change i < 8 at hi; omega) (by change i < 8 at hi; omega)

theorem write_partial_frame {s : Cpu} {n : Nat} (m : Mem) (ptr : Val) (bytes : List (Fin n × UInt8))
    (fits : ∀ i < n, LocalWrites s (ptr + BitVec.ofNat 64 i)) :
    LocalFrame s m (writePartial m ptr bytes) := by
  induction bytes generalizing m with
  | nil => exact fun _ _ => rfl
  | cons item rest ih =>
    have first : LocalFrame s m (m.write (ptr + BitVec.ofNat 64 item.1.val) item.2.toBitVec) := by
      intro a outside
      apply Mem.read_write_ne
      intro hit
      exact outside (hit ▸ fits _ item.1.isLt)
    exact first.trans (ih _)

theorem write_bytes_frame {s : Cpu} (m : Mem) (ptr : Val) (bytes : List UInt8)
    (fits : ∀ i < bytes.length, LocalWrites s (ptr + BitVec.ofNat 64 i)) :
    LocalFrame s m (writeBytes m ptr bytes) := by
  unfold writeBytes
  generalize he : bytes.zipIdx = items
  have inList (it : UInt8 × Nat) (h : it ∈ items) : it.2 < bytes.length := by
    rw [← he] at h
    simpa using List.snd_lt_of_mem_zipIdx h
  clear he
  induction items generalizing m with
  | nil => exact fun _ _ => rfl
  | cons item rest ih =>
    have first : LocalFrame s m (m.write (ptr + BitVec.ofNat 64 item.2) item.1.toBitVec) := by
      intro a outside
      apply Mem.read_write_ne
      intro hit
      exact outside (hit ▸ fits _ (inList item (by simp)))
    exact first.trans (ih _ (fun it mem => inList it (by simp [mem])))

theorem recv_frame {g table socket deadline s u} (e : Entry g table socket deadline s)
    (payload : u.regs.rsi = s.regs.rdx + 56) (sender : u.regs.r8 = s.regs.rsp - 216)
    (length : u.regs.r9 = s.regs.rsp - 216 + 128)
    (completion : ReceiveCompletion) : LocalFrame s u.mem (completion.write u) := by
  let data := match completion.reply with
    | .transferred datagram => writeBytes u.mem u.regs.rsi (datagram.bytes.take packetCapacity)
    | .oversized _ => u.mem
    | .failed _ bytes => writePartial u.mem u.regs.rsi bytes
  have payloadIn : ∀ i < packetCapacity, LocalWrites s (u.regs.rsi + BitVec.ofNat 64 i) := by
    intro i fit
    apply Or.inr
    rw [payload, BitVec.add_assoc]
    change (eventRegion s).Contains (s.regs.rdx + (BitVec.ofNat 64 56 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    apply offset_in (e.regionsValid _ (by simp))
    change 56 + i < 1336
    change i < 1280 at fit
    omega
  have a : LocalFrame s u.mem data := by
    cases h : completion.reply with
    | transferred packet =>
      simp only [data, h]
      apply write_bytes_frame
      intro i fit
      exact payloadIn i (by rw [List.length_take] at fit; omega)
    | oversized _ => simp [data, h, LocalFrame]
    | failed errno bytes => simpa only [data, h] using write_partial_frame u.mem u.regs.rsi bytes payloadIn
  let addr := writePartial data u.regs.r8 completion.senderBytes
  have b : LocalFrame s data addr := by
    apply write_partial_frame
    intro i fit
    apply Or.inl
    rw [sender]
    have place := scratch_span e (width := 216) (off := 0) (i := i) (by decide)
      (by change i < 128 at fit; omega) (by change i < 128 at fit; omega)
    simpa only [BitVec.add_zero] using place
  change LocalFrame s u.mem (completion.reportedSenderLength.elim addr
    fun n => addr.writeSize .d u.regs.r9 (n.zeroExtend 64))
  apply (a.trans b).trans
  cases h : completion.reportedSenderLength with
  | none => exact fun _ _ => rfl
  | some n =>
    apply local_write
    intro i fit
    apply Or.inl
    rw [length]
    exact scratch_span e (width := 216) (off := 128) (by decide)
      (by change i < 4 at fit; omega) (by change i < 4 at fit; omega)

end Discv5.ShellReceive.X86_64.Linux
