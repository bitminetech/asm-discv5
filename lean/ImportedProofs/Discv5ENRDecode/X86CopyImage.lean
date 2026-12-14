import ImportedProofs.Discv5ENRDecode.X86Select
import Equal.Discv5CopyX86_64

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
open Discv5.Copy.X86_64 (ImageLoaded memoryImage)
open Discv5.Bucket.X86_64 (offset_in)

def copyImage := [Discv5.Copy.Image.x86_64.toArray]
def copyBase (base : Val) := base + BitVec.ofInt 64 (-960)
def copyCode (base : Val) : Region := ⟨copyBase base, 9⟩

def copyGrants (a : Authority) : Discv5.Copy.X86_64.Grants where
  executable := a.executable
  readable := a.readable
  writable := a.writable

theorem copy_loaded {base : Val} {s : Cpu}
    (image : loaded copyImage base s) : ImageLoaded base s.mem := by
  unfold ImageLoaded memoryImage
  apply List.ext_getElem
  · simp
  · intro i _ fit
    rw [List.getElem_map, List.getElem_range]
    have same := image i fit
    change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i)) = Discv5.Copy.Image.x86_64[i]! at same
    exact same.trans (getElem!_pos Discv5.Copy.Image.x86_64 i fit)

structure CopyMapping (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu) : Prop where
  code : loaded copyImage (copyBase base) s
  valid : (copyCode base).Valid
  granted : ∀ p, (copyCode base).Contains p → a.executable p ∧ canonical p = true
  outside : ∀ i < 1178, ¬ (copyCode base).Contains (base + BitVec.ofNat 64 i)
  preserved : ∀ i < 9, PreservedAddress s (copyBase base + BitVec.ofNat 64 i)
  apart : ∀ i < 9, OutsideParse base layout s (copyBase base + BitVec.ofNat 64 i)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

theorem CopyMapping.authority (m : CopyMapping base layout a s) (h : ClearRights base layout a s) :
    Crypto.X86_64.Linked.CodeAuthority copyImage (copyBase base) a := by
  refine ⟨?_, h.code.separate⟩
  intro i fit
  exact (m.granted _ (offset_in m.valid fit)).symm

theorem Parsed.copy_image (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (m : CopyMapping base layout a s) : loaded copyImage (copyBase base) u := by
  intro i inside
  obtain ⟨out, link, save, _⟩ := m.preserved i inside
  have same := (p.keeps run h _ (m.apart i inside)).trans
    (run.initial h.toClearRights _ out link save)
  exact (congrArg UInt8.ofBitVec same).trans (m.code i inside)

inductive IsCopy : Edge → Prop where
  | key : IsCopy .key
  | address : IsCopy .address
  | content : IsCopy .content

variable {e : Edge}

theorem IsCopy.target (k : IsCopy e) (base : Val) (layout : LinkLayout) :
    base + BitVec.ofInt 64 (e.destinationOffset layout) = copyBase base := by
  cases k <;> rfl

theorem IsCopy.fits (k : IsCopy e) : e.offset + 5 < 1178 := by cases k <;> decide

theorem IsCopy.enter (k : IsCopy e) (h : ClearRights base layout a s)
    (m : CopyMapping base layout a s) (r : ParseRegisters s t)
    (pc : t.rip = base + BitVec.ofNat 64 e.offset)
    (image : loaded (chunks layout) base t) :
    LinkedReplay (family base layout) a t (edgeTrace e layout t) (e.enter layout base t) := by
  apply e.replay pc r.live image h.code
  · rw [r.push]
    rintro _ ⟨i, inside, rfl⟩
    have g := h.linkGranted _ (offset_in h.linkValid inside)
    exact ⟨g.2.2, g.2.1⟩
  · rw [k.target]
    simpa [copyCode] using (m.granted _ (offset_in m.valid (i := 0) (by decide : 0 < 9))).2

end Discv5.ENRDecode.X86_64
