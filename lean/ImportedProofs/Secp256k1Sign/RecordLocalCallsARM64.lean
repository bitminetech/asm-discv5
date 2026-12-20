import ImportedProofs.Secp256k1Sign.RecordResidentARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
set_option maxRecDepth 42000
set_option maxHeartbeats 3200000

abbrev HeaderAsset (l : LinkLayout) (base work : Address) (kind : Envelope) :=
  ResidentCall work (target l base kind.edge) (base + listStart kind + 16) 19
    (fun j => RLPHeader.ARM64.words[j]!)

abbrev OctetAsset (l : LinkLayout) (base work : Address) :=
  ResidentCall work (target l base .signature) (base + 0xe8) 32
    (fun j => RLPBytes.ARM64.words[j]!)

abbrev CopyAsset (work pc back : Address) :=
  ResidentCall work pc back 12 (fun j => Copy.ARM64.words[j]!)

abbrev BodyAsset (l : LinkLayout) (base work : Address) (kind : Envelope) :=
  CopyAsset work (target l base kind.bodyEdge) (base + bodyStart kind + 12)

structure BufferAccess (work : Address) (m : Memory) : Prop where
  read : ∀ q, (⟨work,2112⟩ : Region).Contains q → m.canRead q 1 = true
  write : ∀ q, (⟨work,2112⟩ : Region).Contains q → m.canWrite q 1 = true

variable {work state base pc back : Address} {s t : State} {m n : Memory}
    {l : LinkLayout} {kind : Envelope} {src dst : Region}

theorem BufferAccess.updated {scope} (a : BufferAccess work m)
    (u : Update scope m n) : BufferAccess work n :=
  ⟨fun q h => u.readable q 1 (a.read q h),fun q h => (u.writes q 1).trans (a.write q h)⟩

theorem BufferAccess.header (a : BufferAccess work s.mem)
    (h : HeaderAsset l base work kind s.mem) (space : SignSpace state work 2032)
    (ip : s.pc = base + listStart kind) (top : s.sp = work) (live : s.status = .Running) :
    HeaderWindow state work (listCall l base kind s) := by
  have e := list_args l base kind s
  have ra := e.link.trans (congrArg (· + 16) ip)
  refine ⟨space.toSpace,e.live.trans live,by rw [e.stack,top];exact space.aligned,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [e.targetPC,e.memory];exact h.image
  · unfold RLPHeader.ARM64.code;rw [e.targetPC];exact h.valid
  · unfold RLPHeader.ARM64.code;rw [e.targetPC];exact h.separate
  · rw [e.memory];exact a.write
  · rw [RLPHeader.ARM64.continuation,ra];exact h.aligned
  · rw [RLPHeader.ARM64.continuation,ra,RLPHeader.ARM64.code,e.targetPC];exact h.outside
  · rw [RLPHeader.ARM64.continuation,ra,e.memory];exact h.resume

theorem BufferAccess.signature_window (a : BufferAccess work s.mem)
    (h : OctetAsset l base work s.mem) (space : SignSpace state work 2032)
    (ip : s.pc = base + 0xdc) (top : s.sp = work) (live : s.status = .Running) :
    SignatureWindow state work (signatureCall l s) := by
  obtain ⟨addr,ra,ok,mem,stack,_⟩ := signature_args l ip
  unfold signatureCall
  refine ⟨space.toSpace,ok.trans live,by rw [stack,top];exact space.aligned,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [addr,mem];exact h.image
  · unfold RLPBytes.ARM64.code;rw [addr];exact h.valid
  · unfold RLPBytes.ARM64.code;rw [addr];exact h.separate
  · rw [mem];exact a.read
  · rw [mem];exact a.write
  · rw [RLPBytes.ARM64.continuation,ra];exact h.aligned
  · rw [RLPBytes.ARM64.continuation,ra,RLPBytes.ARM64.code,addr];exact h.outside
  · rw [RLPBytes.ARM64.continuation,ra,mem];exact h.resume

theorem copy_admission (h : CopyAsset work pc back s.mem)
    (ip : s.pc = pc) (ra : s.readReg64 .lr = back)
    (top : s.sp.toNat % 16 = 0) (live : s.status = .Running)
    (apart : (⟨pc,48⟩ : Region).Disjoint dst)
    (r : ∀ q, src.Contains q → s.mem.canRead q 1 = true)
    (w : ∀ q, dst.Contains q → s.mem.canWrite q 1 = true) :
    CopyLoan src dst s := by
  subst pc back
  refine ⟨⟨h.image,live,?_⟩,h.valid,apart,top,h.aligned,h.resume,r,w⟩
  rintro ⟨j,fit,eq⟩
  apply h.outside
  change s.readReg64 .lr = _ at eq
  rw [eq]
  exact offset_in h.valid fit

theorem BufferAccess.body (a : BufferAccess work s.mem)
    (h : BodyAsset l base work kind s.mem) (space : SignSpace state work 2032)
    (ip : s.pc = base + bodyStart kind) (top : s.sp = work) (live : s.status = .Running) :
    CopyLoan (scratchInput work) (scratchOutput work) (bodyCall l base kind s) := by
  have e := body_args l base kind s
  have ra := e.link.trans (congrArg (· + 12) ip)
  have image : BodyAsset l base work kind (bodyCall l base kind s).mem := by rw [e.memory];exact h
  refine copy_admission image e.targetPC ra (by rw [e.stack,top];exact space.aligned) (e.live.trans live) ?_ ?_ ?_
  · intro q hit sub
    apply h.separate q hit
    have fit := space.workValid
    simp only [scratchOutput,window,Region.Contains,offset_nat (by omega : work.toNat + 1408 < 2^64)] at sub ⊢
    omega
  · intro q hit
    rw [e.memory]
    apply a.read
    simp only [scratchInput,Region.Contains] at hit ⊢
    omega
  · intro q hit
    rw [e.memory]
    apply a.write
    have fit := space.workValid
    simp only [scratchOutput,window,Region.Contains,offset_nat (by omega : work.toNat + 1408 < 2^64)] at hit ⊢
    omega

end Discv5.RecordBuild.ARM64
