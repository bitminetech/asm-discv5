import Proofs.Discv5SessionPutRISCV64Scalar

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord word_regs)
open Discv5.SessionFind.RISCV64 (volatile executeScalar)

theorem Cursor.loadAt {p : Placement} {initial s : Machine} {base origin : Address} {i j : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (dst : Register) (v : RegisterType dst) (clobbered : volatile dst = true) (isNotPC : dst ≠ .nextPC)
    (src reg : regidx) (imm : BitVec 12)
    (known : (rX_bits src).run (prepared base i s) = .ok origin (prepared base i s))
    (span : SpanOf (Readable p initial) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (written : (wX_bits reg (mappedBytes (view p (prepared base i s)) (origin + imm.signExtend 64) 8)).run
      (prepared base i s) = .ok () (put (prepared base i s) dst v))
    (opcode : (siteAt i).scalar = .LOAD (imm, src, reg, false, 8))
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    PatchSegment p initial base s [observed s (sitePC base i) (siteAt i)] (writeAdvance base i j s dst v) ∧
      Cursor p initial base j (writeAdvance base i j s dst v) := by
  have next : (put (prepared base i s) dst v).regs.get? .nextPC = some (sitePC base j) := by
    rw [read_put_other _ _ _ _ (Ne.symm isNotPC)]
    unfold prepared
    rw [read_put, fall_site successor]
  apply c.advancePatch entry (by rw [opcode]; exact load_word entry c.preparedFrame src reg imm known span aligned written)
    _ next (c.preparedFrame.put dst v clobbered)
  intro phys value peer
  rw [opcode]
  exact patch_load_word entry c.preparedFrame peer value src reg imm known span aligned written

def storeAdvance (p : Placement) (base : Address) (i j : Index) (s : Machine) (dst word : Address) : Machine :=
  put (patchWord (prepared base i s) (p.physical dst) word) .PC (sitePC base j)

theorem Cursor.storeAt {p : Placement} {initial s : Machine} {base origin word addr : Address} {i j : Index}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (pointer reg : regidx) (imm : BitVec 12)
    (known : (rX_bits pointer).run (prepared base i s) = .ok origin (prepared base i s))
    (source : (rX_bits reg).run (prepared base i s) = .ok word (prepared base i s))
    (addressAt : origin + imm.signExtend 64 = addr)
    (span : SpanOf (Writable p initial) addr 8) (aligned : addr.toNat % 8 = 0)
    (opcode : (siteAt i).scalar = .STORE (imm, reg, pointer, 8))
    (successor : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    PatchSegment p initial base s [observed s (sitePC base i) (siteAt i)] (storeAdvance p base i j s addr word) ∧
      Cursor p initial base j (storeAdvance p base i j s addr word) := by
  let u := prepared base i s
  let v := patchWord u (p.physical addr) word
  have native := store_word pointer reg imm (entry.platform.writeWord u c.preparedFrame.1 _ span aligned)
    aligned known addressAt source
  have next : v.regs.get? .nextPC = some (sitePC base j) := by
    unfold v u prepared
    rw [word_regs, read_put, fall_site successor]
  apply c.advancePatch entry (by rw [opcode]; exact native) _ next (c.preparedFrame.patch entry span aligned)
  intro phys value peer
  rw [opcode]
  have actualSpan : SpanOf (Writable p initial) (origin + imm.signExtend 64) 8 := addressAt.symm ▸ span
  have actualAligned : (origin + imm.signExtend 64).toNat % 8 = 0 := addressAt.symm ▸ aligned
  have patched := patch_store_word entry c.preparedFrame peer value reg pointer imm known actualSpan actualAligned source
  simpa only [addressAt] using patched

end Discv5.SessionPut.RISCV64
