import ImportedProofs.Discv5ENRDecode.X86CopyImage

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64
open Discv5.Bucket.X86_64 (offset_in)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {e : Edge} {src dst : Val} {n : Nat}

structure CopySlice (base : Val) (a : Authority) (s : Cpu) (src dst : Val) (n : Nat) : Prop where
  read : Readable a src n
  valid : (Region.mk dst n).Valid
  separate : (Region.mk src n).Disjoint (Region.mk dst n)
  code : (copyCode base).Disjoint (Region.mk dst n)
  link : (clearLink s).Disjoint (Region.mk dst n)
  write : ∀ p, (Region.mk dst n).Contains p → a.writable p

theorem IsCopy.entry (k : IsCopy e) (h : ClearRights base layout a s)
    (m : CopyMapping base layout a s) (r : ParseRegisters s t)
    (pc : t.rip = base + BitVec.ofNat 64 e.offset)
    (image : loaded (chunks layout) base t) (callee : loaded copyImage (copyBase base) t)
    (toPtr : t.regs.get .rdi = dst) (fromPtr : t.regs.get .rsi = src)
    (count : (t.regs.get .rdx).toNat = n) (area : CopySlice base a s src dst n) :
    Entry (copyGrants a) (e.enter layout base t) := by
  let c := e.enter layout base t
  have addr : c.rip = copyBase base := k.target _ _
  have sp : c.regs.rsp = callSlot s := r.push
  have back := h.code.code (e.offset + 5) (by rw [size_eq]; exact k.fits)
  have stk : stack c = clearLink s := by rw [stack, sp]; rfl
  have size : c.regs.rdx.toNat = n := count
  have input : source c = ⟨src, n⟩ := by rw [source, size, show c.regs.rsi = src from fromPtr]
  have output : destination c = ⟨dst, n⟩ := by rw [destination, size, show c.regs.rdi = dst from toPtr]
  have region : code c = copyCode base := by rw [code, addr]; rfl
  have link : continuation c = base + BitVec.ofNat 64 (e.offset + 5) := e.link _ _ _
  refine ⟨?_, r.live, r.forward, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, link.symm ▸ back.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ImageLoaded c.rip c.mem
    rw [addr]
    exact copy_loaded ((k.enter h m r pc image).keeps_code (m.authority h) callee)
  · rw [region]; exact m.valid
  · rw [input]; exact area.read.valid
  · rw [output]; exact area.valid
  · rw [stk]; exact h.linkValid
  · rw [input, output]; exact area.separate
  · rw [region, output]; exact area.code
  · rw [stk, output]; exact area.link
  · rw [sp, callSlot, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, h.alignment]
    decide
  · rw [region, link]; exact m.outside _ k.fits
  · rw [link]; exact back.2
  · rw [region]; exact fun p inside => (m.granted p inside).1
  · rw [input]; exact area.read.allowed
  · rw [stk]; exact fun p inside => (h.linkGranted p inside).1
  · rw [output]; exact area.write

end Discv5.ENRDecode.X86_64
