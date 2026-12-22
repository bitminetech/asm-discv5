import ImportedProofs.Secp256k1Sign.StepCursorPiecesX86_64
import ImportedProofs.Secp256k1Sign.StepFieldReadsX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {a size kind : Word} {load : Word → Word}

theorem header_reads (first : inScan base b s p n) : CursorBlock n (headerPath s) := by
  have h := HeaderReads.checked
  apply (h.gateCode.widen (Nat.zero_le n)).append
  split
  · exact .nil _
  have room : (remaining s).toNat = n := first.2.toPending.left
  have a := h.remainingCode.widen (Nat.zero_le n)
  unfold itemPath
  split
  · exact a
  next enough =>
    rw [BitVec.lt_def] at enough
    change ¬(remaining s).toNat < 16 at enough
    have b := a.append (h.sizeCode.widen (by omega))
    have c := b.append (h.alignCode.widen (Nat.zero_le n))
    have d := c.append (h.boundCode.widen (Nat.zero_le n))
    split_ifs
    · exact b
    · exact c
    · exact d
    · exact d.append (h.kindCode.widen (by omega))

theorem field_reads (t : Tag) : CursorBlock t.minimum (fieldPath load a size t) := by
  have h := FieldReads.checked
  have f := HeaderReads.checked
  cases t <;> simp only [fieldPath,Tag.minimum]
  · have b := h.packetCap.append (h.packetFit.widen (by decide))
    have c := b.append (h.packetV4.widen (by decide))
    have d := c.append (h.packetV6.widen (by decide))
    unfold packetPath
    split_ifs
    · exact h.packetCap
    · exact b
    · exact c
    · exact d
    · exact d.append (h.rejectFamily.widen (by decide))
  · unfold nodePath
    split
    · exact h.nodeFit
    · exact h.nodeFit.append (h.nodeDone.widen (by decide))
  · exact (f.finishSimple .lookup).widen (by decide)
  · have a := h.endpointV4.widen (show 32 ≤ 48 by decide)
    have b := a.append (h.endpointV6.widen (by decide))
    have port (v : Word) : CursorBlock 48 (portPath v) := by
      have first := h.portFit.widen (show 24 ≤ 48 by decide)
      unfold portPath
      split
      · exact first
      · exact first.append (h.endpointDone.widen (by decide))
    unfold endpointPath
    split_ifs
    · exact a.append (port _)
    · exact b
    · exact b.append (port _)
  · have a := h.keyEmpty.widen (show 24 ≤ 48 by decide)
    have b := a.append (h.keyCap.widen (by decide))
    have c := b.append h.valueCap
    have d := c.append (h.valueFit.widen (by decide))
    unfold entryPath
    split_ifs
    · exact a
    · exact b
    · exact c
    · exact d
    · exact d.append (h.keySetup.widen (by decide))
  · exact (f.finishSimple .opened).widen (by decide)

theorem body_reads : CursorBlock size.toNat (bodyPath load a size kind) := by
  have h := HeaderReads.checked
  unfold bodyPath
  apply CursorBlock.append
  · intro op member
    obtain ⟨t,_,inTest⟩ := List.mem_flatMap.mp member
    exact ((h.tagCode t).widen (Nat.zero_le size.toNat)) op inTest
  cases picked kind tags with
  | some t =>
    have test := (h.minimumCode t).widen (Nat.zero_le size.toNat)
    simp only [taggedPath]
    split
    · exact test
    next room => exact test.append ((field_reads t).widen (Nat.le_of_not_lt room))
  | none =>
    simp only [shellPath]
    apply CursorBlock.widen (m := 0) _ (Nat.zero_le _)
    split_ifs
    · exact h.shellLow
    · exact h.shellLow.append h.shellHigh
    · exact (h.shellLow.append h.shellHigh).append h.shellSize

theorem visit_reads (first : inScan base b s p n) : CursorBlock n (visitPath s b p n) := by
  apply (header_reads first).append
  cases choice : head b p n with
  | done | malformed => exact .nil _
  | item size kind =>
    have view := qword_view s.mem (position s) n
    have pending := first.2.toPending
    have item := pending.item view ((pending.inspect view).trans choice)
    exact body_reads.widen item.fits

theorem key_reads (result : Word) : CursorBlock 0 (keyPath result) := by
  have h := FieldReads.checked
  unfold keyPath
  split
  · exact h.keyTest.append h.keyDone
  · exact h.keyTest

end Discv5.Step.X86_64
