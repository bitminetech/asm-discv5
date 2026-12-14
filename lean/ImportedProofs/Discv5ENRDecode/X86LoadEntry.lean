import ImportedProofs.Discv5ENRDecode.X86LoadImage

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
open Discv5.Bucket.X86_64 (offset_in read_write_word)
open Discv5.LoadBE.X86_64 (Entry returnWord continuation borrowed code)

structure Readable (a : Authority) (ptr : Val) (n : Nat) : Prop where
  valid : (Region.mk ptr n).Valid
  allowed : ∀ p, (Region.mk ptr n).Contains p → a.readable p

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu}
  {e : Edge} {n : Nat} {ptr : Val}

theorem ParseRegisters.push (r : ParseRegisters s t) : t.regs.get .rsp - 8#64 = callSlot s := by
  rw [r.stack, callSlot, BitVec.sub_sub]; rfl

def edgeTrace (e : Edge) (layout : LinkLayout) (t : Cpu) :=
  [(t.rip, e.branch layout, [(⟨true, t.regs.get .rsp - 8#64, 8⟩ : Crypto.ARM64.Imported.DataAccess)])]

theorem IsLoad.enter (k : IsLoad e) (h : ClearRights base layout a s)
    (m : LoadMapping base layout a s) (r : ParseRegisters s t)
    (pc : t.rip = base + BitVec.ofNat 64 e.offset)
    (image : loaded (chunks layout) base t) :
    LinkedReplay (family base layout) a t (edgeTrace e layout t) (e.enter layout base t) := by
  apply e.replay pc r.live image h.code
  · rw [r.push]
    rintro _ ⟨i, inside, rfl⟩
    have g := h.linkGranted _ (offset_in h.linkValid inside)
    exact ⟨g.2.2, g.2.1⟩
  · rw [k.target]
    simpa [loadCode] using (m.granted _ (offset_in m.valid (i := 0) (by decide : 0 < 26))).2

theorem Edge.link (e : Edge) (base : Val) (layout : LinkLayout) (t : Cpu) :
    continuation (e.enter layout base t) = base + BitVec.ofNat 64 (e.offset + 5) :=
  read_write_word _ _ _

set_option maxHeartbeats 2000000
theorem IsLoad.entry (k : IsLoad e) (h : ClearRights base layout a s)
    (m : LoadMapping base layout a s) (r : ParseRegisters s t)
    (pc : t.rip = base + BitVec.ofNat 64 e.offset)
    (image : loaded (chunks layout) base t) (callee : loaded loadImage (loadBase base) t)
    (g : TableRights s a) (small : n ≤ 8)
    (src : t.regs.get .rdi = ptr) (count : t.regs.get .rsi = BitVec.ofNat 64 n)
    (w : Readable a ptr n) :
    Entry (loadGrants a) (e.enter layout base t) n := by
  let c := e.enter layout base t
  have addr : c.rip = loadBase base := k.target _ _
  have sp : c.regs.rsp = callSlot s := r.push
  have ip : c.regs.rdi = ptr := src
  have back := h.code.code (e.offset + 5) (by rw [size_eq]; exact k.fits)
  have stack : returnWord c = clearLink s := by rw [returnWord, sp]; rfl
  have input : borrowed c n = ⟨ptr, n⟩ := by rw [borrowed, ip]
  have region : code c = loadCode base := by rw [code, addr]; rfl
  have link : continuation c = base + BitVec.ofNat 64 (e.offset + 5) := e.link _ _ _
  have canonicalAt (i : Nat) (fit : i < 26) : canonical (c.rip + BitVec.ofNat 64 i) = true := by
    rw [addr]; exact (m.granted _ (offset_in m.valid fit)).2
  refine ⟨r.live, small, count, ?_, ?_, ?_, ?_, ?_, r.forward, ?_, canonicalAt 25 (by decide),
    canonicalAt 2 (by decide), link.symm ▸ back.1, ?_, ?_, ?_, ?_, ?_⟩
  · change Discv5.LoadBE.X86_64.ImageLoaded c.rip c.mem
    rw [addr]
    exact load_loaded ((k.enter h m r pc image).keeps_code (m.authority h) callee)
  · rw [region]; exact m.valid
  · rw [input]; exact w.valid
  · rw [stack]; exact h.linkValid
  · rw [sp, callSlot, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, h.alignment]
    decide
  · rw [sp]
    have eq : callSlot s + 8 = localBase s + 0#64 := by unfold callSlot localBase; bv_omega
    rw [eq]
    exact (g.load 0 (by decide) _ ⟨0, (by decide : 0 < 8), by simp⟩).1
  · rw [region]; exact fun p inside => (m.granted p inside).1
  · rw [input]; exact w.allowed
  · rw [stack]; exact fun p inside => (h.linkGranted p inside).1
  · rw [region, link]; exact m.outside _ k.fits
  · rw [link]; exact back.2

end Discv5.ENRDecode.X86_64
