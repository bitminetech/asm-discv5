import ImportedProofs.Secp256k1Sign.InvocationX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Region Authority BorrowScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Environment platformState)
open Crypto.X86_64.Linked (LinkedSchedule Family)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Secp256k1.Sign (operation scalarSite fieldKind)
open Crypto.Secp256k1.Sign.X86_64 (borrowScope linkedText destination ProtectedCode)
open Crypto.Secp256k1.PointAdd.X86_64 (fieldImage)
open Discv5.IDVerify.X86_64 (digestSetup)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 4800000
set_option maxRecDepth 30000

theorem scheduled_platform {ι : Type} {f : Family ι} {a : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s t events}
    (run : LinkedSchedule f a env tick s events t) :
    platformState t = platformState s := by
  induction run with
  | nil => rfl
  | step live _ form _ _ _ ih => exact ih.trans (f.platform form _ live)

def RegionOf {ι : Type} (f : Family ι) (i : ι) : Region :=
  ⟨f.address i, byteLength (f.bytes i)⟩

structure TextBounds (base : Val) : Prop where
  parent : ∀ i, (RegionOf (Crypto.Secp256k1.Sign.X86_64.family .linux base) i).Valid
  product : ∀ i, (RegionOf (Crypto.Secp256k1.PointMul.X86_64.family
    (base + destination .linux .multiply)) i).Valid
  inverse : ∀ i, (RegionOf (Crypto.Secp256k1.PointAffine.X86_64.family
    (base + destination .linux .affine)) i).Valid
  field : ∀ j : Fin 9, (⟨base + destination .linux (operation (scalarSite j)),
    byteLength (fieldImage (fieldKind j))⟩ : Region).Valid

theorem TextBounds.text {base : Val} (h : TextBounds base) (child : Cpu) :
    ProtectedCode .linux base (borrowScope false .linux base child) := by
  constructor
  · exact fun i k hk => .inl (.inl (.inr (.inl ⟨i,caller_region_contains_offset _ (h.parent i) k hk⟩)))
  · exact fun i k hk => .inl (.inl (.inr (.inr (.inl ⟨i,caller_region_contains_offset _ (h.product i) k hk⟩))))
  · exact fun i k hk => .inl (.inl (.inr (.inr (.inr (.inl ⟨i,caller_region_contains_offset _ (h.inverse i) k hk⟩)))))
  · exact fun j k hk => .inl (.inl (.inr (.inr (.inr (.inr ⟨j,caller_region_contains_offset _ (h.field j) k hk⟩)))))

structure Held (scope : BorrowScope) (s : Cpu) (base : Val) : Prop where
  images : ∀ p, residentByte base p → scope.protected p
  key : ∀ p, (callerKey s).Contains p → scope.protected p
  privateStack : ∀ p, (stack s).Contains p → scope.exclusive p
  signature : ∀ p, (output s).Contains p → scope.exclusive p

variable {layout : LinkLayout} {s child : Cpu} {scope : BorrowScope} {a : Authority}

theorem Site.protected_bytes (h : Site layout s child)
    (held : Held scope s (signAddress s.rip layout)) (p : Val)
    (seen : (borrowScope false .linux (signAddress s.rip layout) child).protected p) :
    scope.protected p := by
  rcases seen with ((text | pool | link | key | digest) | scratch | result)
  · exact held.images p (.inl text)
  · exact held.images p (.inr pool)
  · rw [h.return_window] at link
    exact .inr (held.privateStack _ (regionSlice_inside _ 1984 8 h.entry.valid
      (by change 1984 + 8 ≤ 2240; decide) p link))
  · rw [h.key_eq] at key
    exact held.key p key
  · exact .inr (held.privateStack _ (h.digest_inside p digest))
  · rw [h.private_window] at scratch
    exact .inr (held.privateStack _ (regionSlice_inside _ 0 1984 h.entry.valid
      (by change 0 + 1984 ≤ 2240; decide) p scratch))
  · rw [h.output_eq] at result
    exact .inr (held.signature p result)

theorem HashStage.forward {env : Environment scope} {tick sha keccak shaWord keccakWord before out}
    (ran : HashStage env s.rip layout a sha keccak shaWord keccakWord tick s before out)
    (args : DigestCallState s.rip s (Edge.digest.enter layout s.rip (execute digestSetup before))) :
    out.flags.df = false :=
  (congrArg (fun z => z.2.2.2.2.2) ran.abi.2.2.2).trans args.forward

theorem Issued.launch {prior : Cpu} {env : Environment scope} {tick : Nat} {caller : Authority}
    (call : Issued layout s.rip prior (inputs s) child)
    (issue : LinkedSchedule (family s.rip layout) caller env tick prior (issueTrace layout prior) child)
    (entry : Buffers s)
    (sp : prior.regs.get .rsp = s.regs.get .rsp - 248#64)
    (key : prior.regs.get .rbx = s.regs.get .rdi)
    (out : prior.regs.get .r15 = s.regs.get .r8)
    (forward : prior.flags.df = false)
    (assets : SignImages s (signAddress s.rip layout) a)
    (bounds : TextBounds (signAddress s.rip layout))
    (mem : ImageMemory (signAddress s.rip layout) s child) (g : Grants s a)
    (held : Held scope s (signAddress s.rip layout)) (rights : ScopedAuthority scope a) :
    ∃ c : Nested false .linux (signAddress s.rip layout), c.cpu = child ∧ c.authority = a ∧
      Launch layout s.rip prior (inputs s) c ∧ Loan c scope := by
  have pos := call.site entry sp key out
  have df : child.flags.df = false :=
    (congrArg (fun z => z.2.2.2.2.2) (scheduled_platform issue)).trans forward
  exact ⟨⟨child,a,pos.invocation assets mem g df,bounds.text child⟩,
    rfl,rfl,call,⟨pos.protected_bytes held,rights⟩⟩

end Discv5.IDSign.X86_64
