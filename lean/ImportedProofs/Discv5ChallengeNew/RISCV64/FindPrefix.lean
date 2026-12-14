import ImportedProofs.Discv5ChallengeNew.RISCV64.LeafPrefix
import ImportedProofs.Discv5ChallengeNew.RISCV64.Find

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (UserDecodeProfile)

set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

theorem find_retireScalar {m out : RegisterMachine} {pc : Addr}
    {site : Discv5.LogDistance.RISCV64.Site} (member : site ∈ Discv5.NodeFind.RISCV64.sites)
    (atPC : m.regs.get? .PC = some pc)
    (ran : (Discv5.NodeFind.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    (retireScalar site.encoding.width site.instr).run m = .ok true out := by
  simp only [Discv5.NodeFind.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ran | exact scalar_from_leaf atPC ran

theorem comparator_retireScalar {m out : RegisterMachine} {pc : Addr}
    {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites)
    (atPC : m.regs.get? .PC = some pc)
    (ran : (Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    (retireScalar site.encoding.width site.instr).run m = .ok true out := by
  simp only [Discv5.Model.ByteEqual.RISCV64.sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ran | exact scalar_from_leaf atPC ran

theorem find_scalar_step_of_replay {m out : RegisterMachine} {pc : Addr}
    {site : Discv5.LogDistance.RISCV64.Site} (member : site ∈ Discv5.NodeFind.RISCV64.sites)
    (profile : UserDecodeProfile m)
    (atPC : m.regs.get? .PC = some pc)
    (fetched : (fetch ()).run m = .ok site.encoding.fetchResult m)
    (decoded : site.encoding.decode.run m = .ok site.instr m)
    (ran : (Discv5.NodeFind.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    stepScalar.run m = .ok (some site.instr) out := by
  have matchEncoding : decodeFetched m site.encoding.fetchResult =
      some (site.encoding.width, .ok site.instr m) := by
    cases encoding : site.encoding <;> rw [encoding] at decoded <;>
      exact congrArg (fun result => some (_, result)) decoded
  exact stepScalar_of_fetch fetched matchEncoding (run_currentlyEnabled_zca _ profile.misa)
    (find_retireScalar member atPC ran)

theorem comparator_scalar_step_of_replay {m out : RegisterMachine} {pc : Addr}
    {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites)
    (profile : UserDecodeProfile m)
    (atPC : m.regs.get? .PC = some pc)
    (fetched : (fetch ()).run m = .ok (Discv5.Model.ByteEqual.RISCV64.fetchResult site.encoding) m)
    (decoded : site.encoding.decode.run m = .ok site.instr m)
    (ran : (Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr).run m = .ok true out) :
    stepScalar.run m = .ok (some site.instr) out := by
  have matchEncoding : decodeFetched m (Discv5.Model.ByteEqual.RISCV64.fetchResult site.encoding) =
      some (site.encoding.width, .ok site.instr m) := by
    cases encoding : site.encoding <;> rw [encoding] at decoded <;>
      exact congrArg (fun result => some (_, result)) decoded
  exact stepScalar_of_fetch fetched matchEncoding (run_currentlyEnabled_zca _ profile.misa)
    (comparator_retireScalar member atPC ran)

end Discv5.ChallengeNew.RISCV64
