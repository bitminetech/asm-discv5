import ImportedProofs.Discv5ENRDecode.RISCV64.DecodeScalar
import ImportedProofs.Discv5ENRDecode.RISCV64.Retire
import ImportedProofs.Discv5ReseedRISCV64.LocalStep
import Models.Discv5LogDistanceRISCV64Replay

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

structure VirtualLocalAt (linked : LinkedImage) (base : Addr) (s : CPU) (site : Site) (op : LocalOp) : Prop where
  member : site ∈ sites linked
  atPC : s.pc = base + BitVec.ofNat 64 site.offset
  projection : localOp site.encoding.width site.instr = some op
  width : op.width = site.encoding.width
  even : s.pc.toNat % 2 = 0
  executable : WrapperFetchPermission s
  bits : instructionBits s.mem s.pc = site.encoding.fetchResult
  valid : op.valid = true
  aligned : op.halfRead s
  data : ∀ a ∈ op.accesses s, a.permitted s.mem = true

theorem virtual_local {linked : LinkedImage} {base : Addr} {site : Site} {op : LocalOp}
    {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (atSite : VirtualLocalAt linked base s site op)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (fetch : FetchAuthority layout m s)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance site.encoding.width).pc))
    (half : HalfData layout (setNextPC m (s.advance site.encoding.width).pc) s)
    (data : VirtualData layout (setNextPC m (s.advance site.encoding.width).pc) s) :
    ∃ out, stepScalar.run m = .ok (some site.instr) out ∧
      VirtualState layout out (op.step s) ∧
      SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧ NativeEffects m out := by
  have loaded := Discv5.Reseed.RISCV64.fetchWrapper view profile fetch atSite.even atSite.executable
  have compressed := run_currentlyEnabled_zca m profile.misa
  have parsed : decodeFetched m (instructionBits s.mem s.pc) =
      some (site.encoding.width, .ok site.instr m) := by
    rw [atSite.bits]
    have fromImage := decoded m compressed profile.landing (run_currentlyEnabled_mul m profile.misa)
      (run_currentlyEnabled_zmmul m profile.misa) atSite.member
    cases shape : site.encoding <;>
      simpa [shape, Encoding.width, Encoding.decode, Encoding.fetchResult, decodeFetched] using fromImage
  have result : VirtualRetires layout m site.encoding.width site.instr (op.step s) := by
    have projection := atSite.projection
    rw [← atSite.width] at projection nextProfile data half ⊢
    exact op.retire view atSite.even atSite.valid nextProfile data half atSite.data atSite.aligned projection
  obtain ⟨next,retired,mapped,stable,framed,effects⟩ := result
  exact ⟨next,stepScalar_of_fetch loaded parsed compressed retired,mapped,stable,framed,effects⟩

end Discv5.ENRDecode.RISCV64
