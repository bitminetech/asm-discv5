import Proofs.Discv5IPFitsX86_64PublicComplete

namespace X86_64.discv5_ip_fits

open Discv5.IPFits.X86_64 Discv5.Baseline

theorem equal : Equal requirements :=
  equal_from_public_trace (fun _ _ _ _ _ _ _ _ ea eb same ra rb => completed_public_trace ea eb same ra rb)

end X86_64.discv5_ip_fits
