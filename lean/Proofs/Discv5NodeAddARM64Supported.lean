import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64Native

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000

theorem linked_images_supported :
    (instructions ++ Discv5.ENREndpoint.ARM64.instructions ++
      Discv5.Model.ByteEqual.ARM64.instructions ++ Discv5.NodeFind.ARM64.instructions ++
      Discv5.IPFits.ARM64.instructions ++ Discv5.Bucket.ARM64.instructions ++
      Discv5.Model.NodeCount.ARM64.instructions ++ Discv5.Zero.ARM64.instructions ++
      Discv5.Copy.ARM64.instructions ++ Discv5.LogDistance.ARM64.instructions ++
      Discv5.IPLAN.ARM64.instructions ++ Discv5.Model.PrefixEqual.ARM64.instructions).all supportedInstruction = true := by
  decide +kernel



end Discv5.NodeAdd.ARM64
